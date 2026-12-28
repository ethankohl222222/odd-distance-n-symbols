"""Draws status.png (needs cairocffi): what is known about f(l, n) after this work."""
import os
import cairocffi as cairo
W, H, S = 860, 470, 2
s = cairo.ImageSurface(cairo.FORMAT_RGB24, W * S, H * S); c = cairo.Context(s); c.scale(S, S)
rgb = lambda h: [int(h[i:i + 2], 16) / 255 for i in (1, 3, 5)]
c.set_source_rgb(1, 1, 1); c.paint()
def text(x, y, t, size=13, col="#191919", bold=False, align="l"):
    c.select_font_face("Liberation Sans", cairo.FONT_SLANT_NORMAL, cairo.FONT_WEIGHT_BOLD if bold else cairo.FONT_WEIGHT_NORMAL)
    c.set_font_size(size); w = c.text_extents(t)[4]
    c.move_to(x - (w / 2 if align == "c" else w if align == "r" else 0), y); c.set_source_rgb(*rgb(col)); c.show_text(t)
EXACT, LATER, CLOSE, OPEN, KNOWN = "#257de0", "#9cc4f2", "#f2c14e", "#e4e4e4", "#6b7280"
def status(l, n):
    if (n == 4 and l <= 7) or (l, n) in ((6, 5), (8, 7), (10, 9), (12, 11), (14, 13)): return KNOWN
    if l == 3 or n == 4 or (n % 4 == 0 and l % 4 != 2) or (n % 2 == 0 and l % 4 == 1): return EXACT
    if (l == 4 and (n % 2 == 1 or n == 6)) or (l, n) == (5, 5): return EXACT
    if l % 4 in (0, 1): return LATER
    if n % 2 == 0: return CLOSE
    return OPEN
text(24, 32, "Where the exact maximum is now known", 17, bold=True)
text(24, 54, "Rows: string length \u2113.  Columns: number of symbols n.", 13, "#666666")
x0, y0, w, h, g = 70, 92, 30, 24, 3
for j, n in enumerate(range(4, 21)): text(x0 + j * (w + g) + w / 2, y0 - 8, str(n), 12, "#666666", align="c")
for i, l in enumerate(range(3, 15)):
    text(x0 - 12, y0 + i * (h + g) + 17, str(l), 12, "#666666", align="r")
    for j, n in enumerate(range(4, 21)):
        c.rectangle(x0 + j * (w + g), y0 + i * (h + g), w, h); c.set_source_rgb(*rgb(status(l, n))); c.fill()
x = x0 + 17 * (w + g) + 18
for k, (col, a, b) in enumerate([(KNOWN, "known before", "exact value"), (EXACT, "exact", "value proved here"), (LATER, "exact later", "for all large n in the row"), (CLOSE, "narrow range", "at most 4 values left"), (OPEN, "not settled", "for these n")]):
    y = 100 + k * 58; c.rectangle(x, y, 18, 18); c.set_source_rgb(*rgb(col)); c.fill()
    text(x + 26, y + 9, a, 13, bold=True); text(x + 26, y + 26, b, 12, "#666666")
text(24, H - 24, "In the other cells, the published lower and upper bounds (June 2026) were \u2113 + 2 apart.", 13)
s.write_to_png(os.path.join(os.path.dirname(os.path.abspath(__file__)), "status.png"))
