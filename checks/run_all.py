"""Run every experiment sequentially in one interpreter with assertions enabled."""
from pathlib import Path
import platform
import runpy
import sys

TESTS = [
    ("assembly",), ("ternary", "11"), ("gaps",), ("tunnels",), ("arcs",), ("schedule",),
    ("detectors",), ("registers",), ("symbolic",), ("local_rules",),
    ("replay", "600"), ("hooks",),
]

def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("Python", platform.python_version(), flush=True)
    here = Path(__file__).resolve().parent
    for name, *args in TESTS:
        print("\n", " ".join([name + ".py", *args]), sep="", flush=True)
        sys.argv = [str(here / (name + ".py")), *args]
        runpy.run_path(sys.argv[0], run_name="__main__")
    print("\nCompleted all", len(TESTS), "checks.", flush=True)

if __name__ == "__main__":
    main()

