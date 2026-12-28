"""Draws growth.png (needs cairocffi): what is known about the growth rate lim f(l, n)/l."""
import os
import cairocffi as cairo

W, H, S = 860, 452, 2
s = cairo.ImageSurface(cairo.FORMAT_RGB24, W * S, H * S); c = cairo.Context(s); c.scale(S, S)
rgb = lambda h: [int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)]
c.set_source_rgb(1, 1, 1); c.paint()
EXACT, RANGE, INK, MUTED, GRID = "#257de0", "#f47230", "#191919", "#666666", "#e4e4e4"


def text(x, y, t, size=13, col=INK, bold=False, align="l"):
    c.select_font_face("Liberation Sans", cairo.FONT_SLANT_NORMAL,
                       cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL)
    c.set_font_size(size); w = c.text_extents(t)[4]
    c.move_to(x - (w / 2 if align == "c" else w if align == "r" else 0), y)
    c.set_source_rgb(*rgb(col)); c.show_text(t)


def prime_power(q):
    for p in range(2, q + 1):
        if q % p == 0:
            while q % p == 0:
                q //= p
            return q == 1
    return False


def is_prime(q):
    return q > 1 and all(q % d for d in range(2, int(q ** 0.5) + 1))


def lower(n):
    """Smallest c = 1 (mod 4) with c(n-2)+2 prime; the growth rate is at least n - 2 + 1/c."""
    c_ = 5
    while not is_prime(c_ * (n - 2) + 2):
        c_ += 4
    return c_


text(24, 32, "How fast does the maximum grow?", 17, bold=True)
text(24, 54, "The growth rate x(n) = lim f(\u2113, n) / \u2113, drawn as its height above n \u2212 2. "
     "Alon and Lubetzky asked for its exact value in 2007.", 13, MUTED)

N0, N1 = 3, 60
x0, x1, ytop, ybot = 70, 830, 110, 330
step = (x1 - x0) / (N1 - N0)
X = lambda n: x0 + (n - N0) * step
Y = lambda v: ybot - v * (ybot - ytop)

# recessive grid and axis labels
for v, lab in [(0, "n \u2212 2"), (1, "n \u2212 1")]:
    c.set_source_rgb(*rgb(GRID)); c.set_line_width(1)
    c.move_to(x0 - 8, Y(v) + 0.5); c.line_to(x1 + 8, Y(v) + 0.5); c.stroke()
    text(x0 - 14, Y(v) + 4, lab, 12, MUTED, align="r")
for n in range(5, N1 + 1, 5):
    text(X(n), ybot + 22, str(n), 12, MUTED, align="c")
text((x0 + x1) / 2, ybot + 42, "number of symbols n", 12, MUTED, align="c")


def dot(x, y, col, r=4.2):
    c.arc(x, y, r + 1.6, 0, 6.2832); c.set_source_rgb(1, 1, 1); c.fill()   # surface ring
    c.arc(x, y, r, 0, 6.2832); c.set_source_rgb(*rgb(col)); c.fill()


for n in range(N0, N1 + 1):
    if n % 2 == 0:
        dot(X(n), Y(0), EXACT)
    elif prime_power(n):
        dot(X(n), Y(1), EXACT)
    else:
        lo = 1 / lower(n)
        w = 6
        c.set_source_rgb(*rgb(RANGE))
        xl, yt, yb = X(n) - w / 2, Y(1), Y(lo)
        r = 3
        c.new_path()
        c.arc(xl + r, yt + r, r, 3.1416, 4.7124); c.arc(xl + w - r, yt + r, r, 4.7124, 0)
        c.arc(xl + w - r, yb - r, r, 0, 1.5708); c.arc(xl + r, yb - r, r, 1.5708, 3.1416)
        c.close_path(); c.fill()
        text(X(n), Y(1) - 10, str(n), 11, INK, align="c")

# direct label for the smallest open case
text(X(15) - 12, Y(0.62), "15 symbols:", 12, INK, align="r")
text(X(15) - 12, Y(0.62) + 16, "between 13.2 and 14", 12, INK, align="r")
c.set_source_rgb(*rgb(MUTED)); c.set_line_width(1)
c.move_to(X(15) - 9, Y(0.62) + 4); c.line_to(X(15) - 5, Y(0.62) + 4); c.stroke()

# legend
ly = 400
dot(34, ly, EXACT); text(46, ly + 4, "exact value known", 13, bold=True)
text(46, ly + 21, "even n: n \u2212 2 (proved earlier here).  Odd prime powers: n \u2212 1 (simplex codes).", 12, MUTED)
c.set_source_rgb(*rgb(RANGE)); c.rectangle(489, ly - 8, 6, 16); c.fill()
text(504, ly + 4, "only a range known", 13, bold=True)
text(504, ly + 21, "odd n that are not prime powers. Lower end: stacking.", 12, MUTED)

s.write_to_png(os.path.join(os.path.dirname(os.path.abspath(__file__)), "growth.png"))
