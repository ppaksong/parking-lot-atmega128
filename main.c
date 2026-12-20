#define F_CPU 16000000UL

#include <avr/io.h>
#include <avr/interrupt.h>
#include <avr/pgmspace.h>
#include <util/delay.h>
#include <util/atomic.h>
#include <stdint.h>

#define MAP_W       20
#define MAP_H       8
#define LANE_IN     2
#define LANE_OUT    5
#define AISLE_X     18
#define GATE_X      1
#define SLOT_X0     3
#define SLOT_X1     17
#define SLOT_COLS   (SLOT_X1 - SLOT_X0 + 1)
#define SLOT_ROWS   4
#define SLOT_TOTAL  (SLOT_COLS * SLOT_ROWS)

#define STEP_MS     500
#define MAX_CARS    6
#define MAX_WAIT    9

#define G_CAR_L     0
#define G_CAR_R     1
#define G_SLOT_L    2
#define G_SLOT_R    3
#define G_BAR_POST  4
#define G_BAR_ARM   5
#define G_BAR_OPEN  6

enum { BTN_START, BTN_IN, BTN_OUT };
enum { CAR_NONE, CAR_ENTER, CAR_EXIT };
static uint8_t started;
static uint8_t running;

static const uint8_t glyphs[8][8] PROGMEM = {

    { 0x00, 0x03, 0x04, 0x0F, 0x1F, 0x1F, 0x0C, 0x00 },
    { 0x00, 0x18, 0x04, 0x1E, 0x1F, 0x1F, 0x06, 0x00 },

    { 0x1F, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x1F },
    { 0x1F, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x1F },

    { 0x18, 0x18, 0x18, 0x1F, 0x1F, 0x18, 0x18, 0x18 },
    { 0x00, 0x00, 0x00, 0x1B, 0x1B, 0x00, 0x00, 0x00 },

    { 0x1A, 0x1A, 0x1A, 0x1A, 0x18, 0x18, 0x18, 0x18 },

    { 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00 },
};

static const uint8_t lcd_bits[4][6] PROGMEM = {
    { 6, 4, 3, 2, 1, 0 },
    { 6, 4, 3, 2, 1, 0 },
    { 7, 5, 4, 3, 2, 1 },
    { 0, 2, 3, 4, 5, 6 },
};

static const uint8_t row_addr[4] PROGMEM = { 0x00, 0x40, 0x14, 0x54 };

static const uint8_t initial_cars[3][2] PROGMEM = {
    { 7, 1 },
    { 11, 3 },
    { 5, 6 },
};

static const char s_splash0[] PROGMEM = "  PARKING LOT  1F  ";
static const char s_splash1[] PROGMEM = "  4 x LCD 20x4 MAP ";
static const char s_splash2[] PROGMEM = " TURN ON [START]   ";
static const char s_splash3[] PROGMEM = " then [IN] / [OUT] ";

static const char m_ready[]  PROGMEM = "RUN - PRESS IN / OUT";
static const char m_run[]    PROGMEM = "RUN";
static const char m_in[]     PROGMEM = "CAR IN  -> ";
static const char m_parked[] PROGMEM = "PARKED AT ";
static const char m_out[]    PROGMEM = "CAR OUT <- ";
static const char m_bye[]    PROGMEM = "CAR LEFT - BYE!";
static const char m_full[]   PROGMEM = "!! FULL - NO SPACE !!";
static const char m_empty[]  PROGMEM = "!! NO CAR TO EXIT !!";
static const char m_stop[]   PROGMEM = "STOP - TURN ON START";

static uint16_t slot_occ[SLOT_ROWS];
static uint16_t slot_reserved[SLOT_ROWS];
static uint16_t slot_seq[SLOT_ROWS][SLOT_COLS];
static uint16_t seq_counter;

static uint8_t  car_kind[MAX_CARS];
static uint8_t  car_x[MAX_CARS], car_y[MAX_CARS];
static uint8_t  car_tx[MAX_CARS], car_ty[MAX_CARS];
static uint8_t  car_moved[MAX_CARS];
static uint8_t  gate_in_open, gate_out_open;

static uint8_t  wait_in, wait_out;
static uint8_t  found_x, found_y;

static volatile uint32_t ms;

#define ALERT_MS    2400
#define ALERT_BLINK 300
static const char *alert_msg;
static uint32_t alert_start;
static uint8_t  alert_shown;

static uint8_t sw_stable;
static uint8_t sw_cnt[3];

ISR(TIMER0_OVF_vect)
{
    TCNT0 = 6;
    ms++;

    uint8_t raw = PIND;
    for (uint8_t i = 0; i < 3; i++) {
        uint8_t bitpos = (uint8_t)(4 - i);
        uint8_t now  = (uint8_t)((raw >> bitpos) & 1);
        uint8_t prev = (uint8_t)((sw_stable >> i) & 1);
        if (now == prev) { sw_cnt[i] = 0; continue; }
        if (++sw_cnt[i] >= 10) {
            sw_cnt[i] = 0;
            sw_stable ^= (uint8_t)(1 << i);
        }
    }
}

static uint8_t sw_prev;
static uint8_t get_presses(void)
{
    uint8_t cur;
    ATOMIC_BLOCK(ATOMIC_RESTORESTATE) { cur = sw_stable; }
    uint8_t pressed = (uint8_t)(sw_prev & (uint8_t)~cur);
    sw_prev = cur;
    return (uint8_t)(pressed & (uint8_t)((1 << BTN_IN) | (1 << BTN_OUT)));
}

static uint8_t start_switch_on(void)
{
    uint8_t v;
    ATOMIC_BLOCK(ATOMIC_RESTORESTATE) { v = sw_stable; }
    return (uint8_t)(!(v & (1 << BTN_START)));
}

EMPTY_INTERRUPT(BADISR_vect)

static uint32_t millis(void)
{
    uint32_t t;
    ATOMIC_BLOCK(ATOMIC_RESTORESTATE) { t = ms; }
    return t;
}

static void port_write(uint8_t lcd, uint8_t v)
{
    switch (lcd) {
        case 0: PORTB = v; break;
        case 1: PORTC = v; break;
        case 2: PORTE = v; break;
        default: PORTF = v; break;
    }
}

static void lcd_nibble(uint8_t lcd, uint8_t rs, uint8_t n)
{
    uint8_t v = 0;
    if (rs)       v |= (uint8_t)(1 << pgm_read_byte(&lcd_bits[lcd][0]));
    if (n & 0x01) v |= (uint8_t)(1 << pgm_read_byte(&lcd_bits[lcd][2]));
    if (n & 0x02) v |= (uint8_t)(1 << pgm_read_byte(&lcd_bits[lcd][3]));
    if (n & 0x04) v |= (uint8_t)(1 << pgm_read_byte(&lcd_bits[lcd][4]));
    if (n & 0x08) v |= (uint8_t)(1 << pgm_read_byte(&lcd_bits[lcd][5]));
    uint8_t en = (uint8_t)(1 << pgm_read_byte(&lcd_bits[lcd][1]));
    port_write(lcd, v);
    port_write(lcd, v | en);
    _delay_us(1);
    port_write(lcd, v);
    _delay_us(1);
}

static void lcd_write(uint8_t lcd, uint8_t val, uint8_t rs)
{
    lcd_nibble(lcd, rs, val >> 4);
    lcd_nibble(lcd, rs, val & 0x0F);
    _delay_us(45);
}

static void lcd_cmd(uint8_t lcd, uint8_t c)
{
    lcd_write(lcd, c, 0);
    if (c <= 0x03) _delay_ms(2);
}

static void lcd_goto(uint8_t lcd, uint8_t row, uint8_t col)
{
    lcd_cmd(lcd, (uint8_t)(0x80 | (pgm_read_byte(&row_addr[row & 3]) + col)));
}

static void lcd_init_all(void)
{
    _delay_ms(50);
    for (uint8_t l = 0; l < 4; l++) port_write(l, 0);
    for (uint8_t l = 0; l < 4; l++) {
        lcd_nibble(l, 0, 0x03); _delay_ms(5);
        lcd_nibble(l, 0, 0x03); _delay_us(150);
        lcd_nibble(l, 0, 0x03); _delay_us(150);
        lcd_nibble(l, 0, 0x02); _delay_us(150);
        lcd_cmd(l, 0x28);
        lcd_cmd(l, 0x08);
        lcd_cmd(l, 0x01);
        lcd_cmd(l, 0x06);
        lcd_cmd(l, 0x40);
        for (uint8_t i = 0; i < 8; i++)
            for (uint8_t j = 0; j < 8; j++)
                lcd_write(l, pgm_read_byte(&glyphs[i][j]), 1);
        lcd_cmd(l, 0x0C);
    }
}

static void map_put(uint8_t cx, uint8_t y, const char *s, uint8_t n)
{
    uint8_t lcd = (uint8_t)((cx >= 20 ? 1 : 0) + (y >= 4 ? 2 : 0));
    lcd_goto(lcd, (uint8_t)(y & 3), (uint8_t)(cx % 20));
    for (uint8_t i = 0; i < n; i++) lcd_write(lcd, (uint8_t)s[i], 1);
}

static void map_line(uint8_t y, const char *buf)
{
    map_put(0, y, buf, 20);
    map_put(20, y, buf + 20, 20);
}

static const int8_t slot_row_tab[MAP_H] PROGMEM = { -1, 0, -1, 1, 2, -1, 3, -1 };

static int8_t slot_row(uint8_t y)
{
    return (int8_t)pgm_read_byte(&slot_row_tab[y & 7]);
}

static uint8_t is_slot(uint8_t x, uint8_t y)
{
    return (x >= SLOT_X0 && x <= SLOT_X1 && slot_row(y) >= 0);
}

static uint8_t slot_get(uint8_t x, uint8_t y)
{
    return (uint8_t)((slot_occ[slot_row(y)] >> (x - SLOT_X0)) & 1);
}

static void slot_set(uint8_t x, uint8_t y, uint8_t v)
{
    uint8_t r = (uint8_t)slot_row(y);
    uint16_t bit = (uint16_t)(1u << (x - SLOT_X0));
    if (v) {
        slot_occ[r] |= bit;
        slot_seq[r][x - SLOT_X0] = ++seq_counter;
    } else {
        slot_occ[r] &= (uint16_t)~bit;
    }
}

static uint8_t slot_reserved_get(uint8_t x, uint8_t y)
{
    return (uint8_t)((slot_reserved[slot_row(y)] >> (x - SLOT_X0)) & 1);
}

static void slot_reserve(uint8_t x, uint8_t y, uint8_t v)
{
    uint8_t r = (uint8_t)slot_row(y);
    uint16_t bit = (uint16_t)(1u << (x - SLOT_X0));
    if (v) slot_reserved[r] |= bit; else slot_reserved[r] &= (uint16_t)~bit;
}

static uint8_t count_free(void)
{
    uint8_t c = 0;
    for (uint8_t r = 0; r < SLOT_ROWS; r++) {
        uint16_t v = (uint16_t)(~(slot_occ[r] | slot_reserved[r]) & ((1u << SLOT_COLS) - 1));
        while (v) { v &= (uint16_t)(v - 1); c++; }
    }
    return c;
}

static void slot_name(char *b, uint8_t x, uint8_t y)
{
    uint8_t n = (uint8_t)(x - SLOT_X0 + 1);
    b[0] = (char)('A' + slot_row(y));
    b[1] = (char)('0' + n / 10);
    b[2] = (char)('0' + n % 10);
}

static int8_t car_at(uint8_t x, uint8_t y)
{
    for (uint8_t i = 0; i < MAX_CARS; i++)
        if (car_kind[i] != CAR_NONE && car_x[i] == x && car_y[i] == y) return (int8_t)i;
    return -1;
}

static uint8_t count_cars(uint8_t kind)
{
    uint8_t n = 0;
    for (uint8_t i = 0; i < MAX_CARS; i++) if (car_kind[i] == kind) n++;
    return n;
}

static int8_t free_car_index(void)
{
    for (uint8_t i = 0; i < MAX_CARS; i++) if (car_kind[i] == CAR_NONE) return (int8_t)i;
    return -1;
}

static void cell_chars(uint8_t x, uint8_t y, char *c)
{
    c[0] = ' '; c[1] = ' ';

    if (car_at(x, y) >= 0) {
        c[0] = G_CAR_L; c[1] = G_CAR_R; return;
    }
    if (is_slot(x, y)) {
        if (slot_get(x, y)) { c[0] = G_CAR_L;  c[1] = G_CAR_R;  }
        else                { c[0] = G_SLOT_L; c[1] = G_SLOT_R; }
        return;
    }
    if (x == 0) {
        if (y == LANE_IN)  { c[0] = '-'; c[1] = '>'; }
        if (y == LANE_OUT) { c[0] = '<'; c[1] = '-'; }
        return;
    }
    if (x == GATE_X) {
        if (y == LANE_IN || y == LANE_OUT) {
            uint8_t open = (y == LANE_IN) ? gate_in_open : gate_out_open;
            if (open) { c[0] = G_BAR_OPEN; c[1] = ' '; }
            else      { c[0] = G_BAR_POST; c[1] = G_BAR_ARM; }
        } else {
            c[1] = '|';
        }
        return;
    }
    if (x == MAP_W - 1) { c[1] = '|'; return; }

    if (y == LANE_IN  && (x % 4) == 0) { c[1] = '>'; return; }
    if (y == LANE_OUT && (x % 4) == 0) { c[1] = '<'; return; }
    if (x == AISLE_X && y == 4)        { c[1] = 'v'; return; }
}

static void draw_cell(uint8_t x, uint8_t y)
{
    static char c[2];
    cell_chars(x, y, c);
    map_put((uint8_t)(x * 2), y, c, 2);
}

static uint8_t put_P(char *b, const char *p)
{
    uint8_t n = 0; char ch;
    while ((ch = (char)pgm_read_byte(p++)) != 0) b[n++] = ch;
    return n;
}

static void draw_top(void)
{
    static char b[40];
    for (uint8_t i = 0; i < 40; i++) b[i] = '=';
    b[0] = 'I'; b[1] = 'N'; b[2] = ' '; b[3] = '+'; b[39] = '+';

    uint8_t fr = count_free();
    uint8_t p = 5;
    b[p++] = '['; b[p++] = ' '; b[p++] = 'F'; b[p++] = 'R'; b[p++] = 'E'; b[p++] = 'E'; b[p++] = ' ';
    b[p++] = (char)('0' + fr / 10); b[p++] = (char)('0' + fr % 10);
    b[p++] = '/';
    b[p++] = (char)('0' + SLOT_TOTAL / 10); b[p++] = (char)('0' + SLOT_TOTAL % 10);
    b[p++] = ' '; b[p++] = ']';

    uint8_t ni = count_cars(CAR_ENTER), no = count_cars(CAR_EXIT);
    uint8_t nw = (uint8_t)(wait_in + wait_out); if (nw > 9) nw = 9;
    p = 20;
    b[p++] = '['; b[p++] = 'I'; b[p++] = 'N'; b[p++] = ' '; b[p++] = (char)('0' + ni);
    b[p++] = ' '; b[p++] = 'O'; b[p++] = 'U'; b[p++] = 'T'; b[p++] = ' '; b[p++] = (char)('0' + no);
    b[p++] = ' '; b[p++] = 'W'; b[p++] = 'A'; b[p++] = 'I'; b[p++] = 'T'; b[p++] = ' '; b[p++] = (char)('0' + nw);
    b[p++] = ']';
    map_line(0, b);
}

static void draw_bottom(const char *msg, uint8_t x, uint8_t y, uint8_t with_name)
{
    static char b[40];
    static char t[36];
    for (uint8_t i = 0; i < 40; i++) b[i] = '=';
    b[0] = 'O'; b[1] = 'U'; b[2] = 'T'; b[3] = '+'; b[39] = '+';

    uint8_t n = put_P(t, msg);
    if (with_name) { slot_name(&t[n], x, y); n = (uint8_t)(n + 3); }
    if (n > 31) n = 31;
    uint8_t start = (uint8_t)(4 + (35 - (n + 4)) / 2);
    b[start] = '['; b[start + 1] = ' ';
    for (uint8_t i = 0; i < n; i++) b[start + 2 + i] = t[i];
    b[start + 2 + n] = ' '; b[start + 3 + n] = ']';
    map_line(7, b);
}

static void draw_map(void)
{
    for (uint8_t y = 1; y <= 6; y++) {
        static char b[40];
        for (uint8_t x = 0; x < MAP_W; x++) cell_chars(x, y, &b[x * 2]);
        map_line(y, b);
    }
    draw_top();
}

static void draw_splash(void)
{
    static char b[20];
    for (uint8_t l = 0; l < 4; l++) {
        for (uint8_t r = 0; r < 4; r++) {
            for (uint8_t i = 0; i < 20; i++) b[i] = ' ';
            if (r == 1) {
                switch (l) {
                    case 0:  put_P(b, s_splash0); break;
                    case 1:  put_P(b, s_splash1); break;
                    case 2:  put_P(b, s_splash2); break;
                    default: put_P(b, s_splash3); break;
                }
            }
            if (r == 2 && l == 0) { b[2] = G_CAR_L; b[3] = G_CAR_R; b[5] = G_CAR_L; b[6] = G_CAR_R; }
            if (r == 2 && l == 2) { b[2] = G_BAR_POST; b[3] = G_BAR_ARM; }
            lcd_goto(l, r, 0);
            for (uint8_t i = 0; i < 20; i++) lcd_write(l, (uint8_t)b[i], 1);
        }
    }
}

static void event_msg(const char *msg, uint8_t x, uint8_t y, uint8_t with_name)
{
    if (alert_msg) return;
    draw_bottom(msg, x, y, with_name);
}

static void alert(const char *msg)
{
    alert_msg   = msg;
    alert_start = millis();
    alert_shown = 1;
    draw_bottom(msg, 0, 0, 0);
}

static uint8_t alert_update(void)
{
    if (!alert_msg) return 0;
    uint32_t t = millis() - alert_start;
    if (t >= ALERT_MS) {
        draw_bottom(alert_msg, 0, 0, 0);
        alert_msg = 0;
        return 0;
    }
    uint8_t on = (uint8_t)(((t / ALERT_BLINK) & 1) == 0);
    if (on != alert_shown) {
        alert_shown = on;
        if (on) draw_bottom(alert_msg, 0, 0, 0);
        else {
            static char b[40];
            for (uint8_t i = 0; i < 40; i++) b[i] = '=';
            b[0] = 'O'; b[1] = 'U'; b[2] = 'T'; b[3] = '+'; b[39] = '+';
            map_line(7, b);
        }
    }
    return 1;
}

static uint16_t rng_state;
static uint16_t rand16(void)
{
    rng_state ^= (uint16_t)millis();
    if (rng_state == 0) rng_state = 0xACE1;
    rng_state ^= (uint16_t)(rng_state << 7);
    rng_state ^= (uint16_t)(rng_state >> 9);
    rng_state ^= (uint16_t)(rng_state << 8);
    return rng_state;
}

static uint8_t find_free_slot(void)
{
    uint8_t n = count_free();
    if (n == 0) return 0;
    uint8_t k = (uint8_t)(rand16() % n);

    for (uint8_t y = 1; y <= 6; y++) {
        if (slot_row(y) < 0) continue;
        for (uint8_t x = SLOT_X0; x <= SLOT_X1; x++) {
            if (slot_get(x, y) || slot_reserved_get(x, y)) continue;
            if (k == 0) { found_x = x; found_y = y; return 1; }
            k--;
        }
    }
    return 0;
}

static uint8_t find_oldest_car(void)
{
    static const uint8_t rows[4] PROGMEM = { 1, 3, 4, 6 };
    uint16_t best = 0xFFFF; uint8_t found = 0;
    for (uint8_t i = 0; i < 4; i++) {
        uint8_t y = pgm_read_byte(&rows[i]);
        for (uint8_t x = SLOT_X0; x <= SLOT_X1; x++) {
            if (slot_get(x, y) && slot_seq[i][x - SLOT_X0] < best) {
                best = slot_seq[i][x - SLOT_X0];
                found_x = x; found_y = y; found = 1;
            }
        }
    }
    return found;
}

static uint8_t try_enter(void)
{
    if (car_at(0, LANE_IN) >= 0) return 0;
    int8_t i = free_car_index();
    if (i < 0) return 0;
    if (!find_free_slot()) { alert(m_full); return 1; }
    slot_reserve(found_x, found_y, 1);
    car_kind[i] = CAR_ENTER;
    car_x[i] = 0; car_y[i] = LANE_IN;
    car_tx[i] = found_x; car_ty[i] = found_y;
    car_moved[i] = 1;
    draw_cell(0, LANE_IN);
    event_msg(m_in, found_x, found_y, 1);
    return 1;
}

static uint8_t try_exit(void)
{
    int8_t i = free_car_index();
    if (i < 0) return 0;
    if (!find_oldest_car()) { alert(m_empty); return 1; }
    slot_set(found_x, found_y, 0);
    slot_reserve(found_x, found_y, 1);
    car_kind[i] = CAR_EXIT;
    car_x[i] = found_x; car_y[i] = found_y;
    car_moved[i] = 1;
    draw_cell(found_x, found_y);
    event_msg(m_out, found_x, found_y, 1);
    return 1;
}

static void next_cell(uint8_t i)
{
    uint8_t x = car_x[i], y = car_y[i];
    found_x = x; found_y = y;

    if (car_kind[i] == CAR_ENTER) {
        uint8_t ty = car_ty[i], tx = car_tx[i];
        uint8_t near_in = (ty == 1 || ty == 3);
        if (y == LANE_IN) {
            if (near_in && x == tx) { found_y = ty; return; }
            if (x < AISLE_X)        { found_x = (uint8_t)(x + 1); return; }
            found_y = (uint8_t)(y + 1); return;
        }
        if (x == AISLE_X && y < LANE_OUT) { found_y = (uint8_t)(y + 1); return; }
        if (y == LANE_OUT) {
            if (x == tx) { found_y = ty; return; }
            found_x = (uint8_t)(x - 1); return;
        }
    } else {
        if (is_slot(x, y)) { found_y = (y == 1 || y == 3) ? LANE_IN : LANE_OUT; return; }
        if (y == LANE_IN) {
            if (x < AISLE_X) { found_x = (uint8_t)(x + 1); return; }
            found_y = (uint8_t)(y + 1); return;
        }
        if (x == AISLE_X && y < LANE_OUT) { found_y = (uint8_t)(y + 1); return; }
        if (y == LANE_OUT) { found_x = (uint8_t)(x - 1); return; }
    }
}

static uint8_t step_car(uint8_t i)
{
    uint8_t x = car_x[i], y = car_y[i];

    if (car_kind[i] == CAR_EXIT && x == 0 && y == LANE_OUT) {
        car_kind[i] = CAR_NONE;
        draw_cell(0, LANE_OUT);
        event_msg(m_bye, 0, 0, 0);
        return 1;
    }
    if (car_kind[i] == CAR_ENTER && x == 0 && y == LANE_IN && !gate_in_open) {
        gate_in_open = 1;
        draw_cell(GATE_X, LANE_IN);
        return 1;
    }
    if (car_kind[i] == CAR_EXIT && x == GATE_X + 1 && y == LANE_OUT && !gate_out_open) {
        gate_out_open = 1;
        draw_cell(GATE_X, LANE_OUT);
        return 1;
    }

    next_cell(i);
    uint8_t nx = found_x, ny = found_y;
    if (car_at(nx, ny) >= 0) return 0;

    car_x[i] = nx; car_y[i] = ny;
    if (car_kind[i] == CAR_EXIT && is_slot(x, y)) slot_reserve(x, y, 0);
    draw_cell(x, y);
    draw_cell(nx, ny);

    if (car_kind[i] == CAR_ENTER && nx == car_tx[i] && ny == car_ty[i]) {
        car_kind[i] = CAR_NONE;
        slot_reserve(nx, ny, 0);
        slot_set(nx, ny, 1);
        draw_cell(nx, ny);
        event_msg(m_parked, nx, ny, 1);
    }
    return 1;
}

static void update_gates(void)
{
    if (gate_in_open && car_at(GATE_X, LANE_IN) < 0 && car_at(0, LANE_IN) < 0) {
        gate_in_open = 0; draw_cell(GATE_X, LANE_IN);
    }
    if (gate_out_open && car_at(GATE_X, LANE_OUT) < 0 && car_at(GATE_X + 1, LANE_OUT) < 0) {
        gate_out_open = 0; draw_cell(GATE_X, LANE_OUT);
    }
}

static void step_all(void)
{
    for (uint8_t i = 0; i < MAX_CARS; i++) car_moved[i] = 0;

    for (uint8_t pass = 0; pass < MAX_CARS; pass++) {
        uint8_t any = 0;
        for (uint8_t i = 0; i < MAX_CARS; i++) {
            if (car_kind[i] == CAR_NONE || car_moved[i]) continue;
            if (step_car(i)) { car_moved[i] = 1; any = 1; }
        }
        if (!any) break;
    }
    update_gates();
}

static void reset_lot(void)
{
    for (uint8_t r = 0; r < SLOT_ROWS; r++) { slot_occ[r] = 0; slot_reserved[r] = 0; }
    seq_counter = 0;
    for (uint8_t i = 0; i < 3; i++)
        slot_set(pgm_read_byte(&initial_cars[i][0]), pgm_read_byte(&initial_cars[i][1]), 1);
    for (uint8_t i = 0; i < MAX_CARS; i++) car_kind[i] = CAR_NONE;
    gate_in_open = gate_out_open = 0;
    wait_in = wait_out = 0;
    draw_map();
    draw_bottom(m_ready, 0, 0, 0);
}

__attribute__((noinline)) static void io_init(void)
{

    MCUCSR = (1 << JTD);
    MCUCSR = (1 << JTD);

    DDRB = 0xFF; PORTB = 0;
    DDRC = 0xFF; PORTC = 0;
    DDRE = 0xFF; PORTE = 0;
    DDRF = 0xFF; PORTF = 0;

    DDRD  &= (uint8_t)~0x1C;
    PORTD |= 0x1C;
    EIMSK = 0;
    _delay_ms(2);
    {
        uint8_t raw = PIND;
        sw_stable = (uint8_t)(((raw >> 4) & 1) | (((raw >> 3) & 1) << 1) | (((raw >> 2) & 1) << 2));
        sw_prev   = sw_stable;
    }

    TCCR0 = (1 << CS02);
    TCNT0 = 6;
    TIMSK |= (1 << TOIE0);
}

int main(void)
{
    io_init();
    lcd_init_all();
    draw_splash();
    sei();

    static uint32_t last_step;

    for (;;) {
        uint8_t ev = get_presses();
        uint8_t sw_on = start_switch_on();

        if (!started) {
            if (sw_on) {
                reset_lot();
                started = 1;
                running = 1;
                last_step = millis();
            }
            continue;
        }

        if (running && !sw_on) {
            running = 0;
            alert_msg = 0;
            draw_bottom(m_stop, 0, 0, 0);
        } else if (!running && sw_on) {
            running = 1;
            last_step = millis();
            draw_bottom(m_run, 0, 0, 0);
        }

        if (ev & (1 << BTN_IN)) {
            if (!running || !try_enter()) { if (wait_in + wait_out < MAX_WAIT) wait_in++; }
            draw_top();
        }
        if (ev & (1 << BTN_OUT)) {
            if (!running || !try_exit()) { if (wait_in + wait_out < MAX_WAIT) wait_out++; }
            draw_top();
        }

        if (!running) continue;
        alert_update();

        uint32_t now = millis();
        if (now - last_step >= STEP_MS) {
            last_step += STEP_MS;
            step_all();

            while (wait_out && try_exit()) wait_out--;
            while (wait_in  && try_enter()) wait_in--;
            draw_top();
        }
    }
}
