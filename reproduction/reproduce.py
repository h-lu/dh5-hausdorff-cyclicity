#!/usr/bin/env python3
"""Build the DH5 paper twice in fresh directories and compare exact checks."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
SOURCES = (
    "dh5.tex", "introduction.tex", "geometry.tex", "rotation.tex",
    "passage.tex", "infinity.tex", "cubic.tex", "line.tex",
    "comparison.tex", "examples.tex", "projection.tex", "literature.tex",
    "figures/graphic.tex", "figures/fold.tex", "figures/slopes.tex",
    "figures/line.tex",
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def execute(arguments, work, env):
    result = subprocess.run(arguments, cwd=work, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, errors="replace")
    if result.returncode:
        raise RuntimeError(result.stdout[-4000:])
    return result.stdout


def check_inputs(work):
    """Require all listed sources and refuse local auxiliary source inputs."""
    visited = set()
    for record in (work / "dh5.fls").read_text(errors="replace").splitlines():
        if not record.startswith("INPUT "):
            continue
        path = (work / record[6:]).resolve()
        if path.is_relative_to(ROOT / "reference"):
            raise RuntimeError(f"Unexpected reference input: {path}")
        if path.suffix == ".tex" and path.is_relative_to(work):
            visited.add(path.relative_to(work).as_posix())
        elif path.suffix == ".tex" and path.is_relative_to(ROOT / "manuscript"):
            raise RuntimeError(f"Source outside isolated build: {path}")
    if visited != set(SOURCES):
        raise RuntimeError(f"TeX input mismatch: {sorted(visited ^ set(SOURCES))}")


def clean_build(work):
    work.mkdir()
    (work / "figures").mkdir()
    for name in SOURCES:
        shutil.copyfile(ROOT / "manuscript" / name, work / name)
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797728100",
               FORCE_SOURCE_DATE="1", TZ="UTC", TEXINPUTS="." + os.pathsep)
    args = ["pdflatex", "-no-shell-escape", "-recorder", "-halt-on-error",
            "-file-line-error", "-interaction=nonstopmode", "dh5.tex"]
    for pass_number in range(1, 4):
        execute(args, work, env)
        crossrefs = [(work / name).read_bytes() for name in ("dh5.aux", "dh5.out")]
        if pass_number == 2:
            previous = crossrefs
    if crossrefs != previous:
        raise RuntimeError("References did not settle on the third pass.")
    check_inputs(work)
    log = (work / "dh5.log").read_text(errors="replace")
    defects = [line for line in log.splitlines()
               if re.search(r"Warning:|^Overfull|Missing character:|^! |undefined references", line)]
    if defects:
        raise RuntimeError("Final typesetting diagnostics:\n" + "\n".join(defects))
    count = re.search(r"Output written on dh5\.pdf \((\d+) pages", log)
    if not count:
        raise RuntimeError("No complete pdflatex output.")
    return (work / "dh5.pdf").read_bytes(), int(count.group(1))


def exact_checks(work):
    """Recompute the identities independently of any saved test inventory."""
    source = ROOT / "verification" / "check_identities.py"
    shutil.copyfile(source, work / source.name)
    print(execute([sys.executable, "-B", source.name, "--report", "identities.json"],
                  work, os.environ), end="")
    report = (work / "identities.json").read_bytes()
    expected = (ROOT / "verification" / "identities.json").read_bytes()
    if json.loads(report) != json.loads(expected):
        raise RuntimeError("The fresh check inventory differs from the distributed one.")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, nargs="?", default=Path("rebuilt-dh5"),
                        help="New or empty directory (default: rebuilt-dh5).")
    args = parser.parse_args()
    dest = args.destination.resolve()
    if dest.exists() and (not dest.is_dir() or any(dest.iterdir())):
        parser.error("Choose a new or empty destination directory.")
    if not shutil.which("pdflatex"):
        parser.error("The pdflatex executable must be on PATH.")
    with tempfile.TemporaryDirectory(prefix="dh5-check-") as temporary:
        work = Path(temporary).resolve()
        inventory = exact_checks(work)
        pdf, pages = clean_build(work / "first")
        alternate, count = clean_build(work / "second")
        if pdf != alternate or count != pages:
            raise RuntimeError("Two clean builds differ.")
        print(f"PASS: isolated PDF builds agree byte for byte ({pages} pages).")
    dest.mkdir(parents=True, exist_ok=True)
    for name, data in (("dh5.pdf", pdf), ("identities.json", inventory)):
        with (dest / name).open("xb") as output:
            output.write(data)
        print(f"{digest(data)}  {name}")


if __name__ == "__main__":
    main()
