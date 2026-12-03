"""Check the four blank-tape machines, one at a time, with the standard library."""

from pathlib import Path
import re
import subprocess
import sys


MACHINES = (
    ("row17-26x2", 26, 2),
    ("row6-25x2", 25, 2),
    ("q5-15x3", 15, 3),
    ("q5-10x4", 10, 4),
)


def check_table(path, states, colors):
    lines = path.read_text(encoding="ascii").splitlines()
    assert len(lines) == states, path
    destinations = set()
    for state, line in enumerate(lines, 1):
        label, *edges = line.split()
        assert int(label) == state and len(edges) == colors, (path, line)
        for edge in edges:
            match = re.fullmatch(r"(\d+)[LR](\d+)", edge, re.ASCII)
            assert match, (path, edge)
            ink, target = map(int, match.groups())
            assert ink < colors and target <= states, (path, edge)
            destinations.add(target)
    assert 0 in destinations, path


def main():
    if not __debug__:
        sys.exit("Run without -O so the proof checks are enabled.")
    root = Path(__file__).resolve().parent
    for name, states, colors in MACHINES:
        directory = root / name
        check_table(directory / "transitions.txt", states, colors)
        print(f"\n{name}: {states} states, {colors} symbols, {states * colors} instructions", flush=True)
        subprocess.run(
            [sys.executable, "-B", str(directory / "verify.py")], check=True, timeout=180
        )
    print("\nAll four machines passed.")


if __name__ == "__main__":
    main()
