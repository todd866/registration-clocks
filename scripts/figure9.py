"""Read Figure 9 from the archived Poudel et al. PDF. Needs Poppler pdfimages.

Output the nearest hundredth for each marker. Abort if either panel axes or
marker bounding boxes are inconsistent with the archived plot. Pixel checks
concern graphical extraction alone, not the uncertainty of the fitted deltas.
"""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import sys
SOURCE = Path(sys.argv[1]) if len(sys.argv) == 2 else Path('source.pdf')
# Centres of black axes in the second embedded raster, measured in pixels.
LEFT = (219, 721, 1223)
TOP = (143, 624, 1105)
SIDE = 402


def raster():
    with TemporaryDirectory() as temp:
        stem = Path(temp) / "panel"
        run(["pdfimages", "-f", "12", "-l", "12", SOURCE, stem], check=True)
        with Path(str(stem) + "-001.ppm").open("rb") as stream:
            assert stream.readline().strip() == b"P6"
            assert stream.readline().split() == [b"1647", b"1677"]
            assert stream.readline().strip() == b"255"
            return stream.read()


def panel(data, left, top):
    def pixel(x, y):
        i = 3 * ((top + y) * 1647 + left + x)
        return data[i:i+3]

    for edge in [0, SIDE]:
        for axis in (lambda i: pixel(i, edge), lambda i: pixel(edge, i)):
            assert sum(max(axis(i)) < 100 for i in range(SIDE)) > .93 * SIDE
    marks = [[], [], []]
    for y in range(2, SIDE - 1):
        for x in range(2, SIDE - 1):
            r, g, b = pixel(x, y)
            if b > 150 and max(r, g) < 100:
                marks[0].append((x, y))
            if r > 150 and max(g, b) < 100:
                marks[1].append((x, y))
            if g > 60 and g - max(r, b) > 40:
                marks[2].append((x, y))
    for points in marks:
        for k, coords in enumerate(zip(*points, strict=True)):
            assert 14 <= max(coords) - min(coords) <= 25
            center = (max(coords) + min(coords)) / 2
            position = (center if k == 0 else SIDE - center) * 30 / SIDE
            assert abs(position - round(position)) < .20
            yield f"0.{60 + round(position)}"
        assert points


if __name__ == "__main__":
    pixels = raster()
    print("subject,heart_pre,eeg_pre,heart_during,eeg_during,heart_post,eeg_post")
    for index in range(9):
        values = list(panel(pixels, LEFT[index % 3], TOP[index // 3]))
        assert len(values) == 6
        print(index + 1, *values, sep=",")
