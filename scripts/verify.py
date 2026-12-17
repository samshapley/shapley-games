"""Check each Lean file from source, with a fresh output folder and one process at a time.

Use 'lake env python3 scripts/verify.py' after installing mathlib's cache.
The root file lists the principal declarations for the axiom audit.
"""

import os
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:public\s+)?import\s+(Shapley\.[\w.]+)\s*$", re.MULTILINE)
REQUEST = re.compile(r"^#print axioms\s+([\w.]+)\s*$", re.MULTILINE)
REPORT = re.compile(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]")


def check():
    os.chdir(ROOT)
    if not os.environ.get("LEAN_PATH"):
        sys.exit("Run lake env python3 scripts/verify.py from the project root.")
    sources = {
        p.with_suffix("").as_posix().replace("/", "."): p
        for p in [Path("Shapley.lean"), *sorted(Path("Shapley").rglob("*.lean"))]
    }
    done, visiting, reports = set(), set(), {}
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with TemporaryDirectory(prefix="shapley-") as output:
        env["LEAN_PATH"] = output + os.pathsep + env["LEAN_PATH"]

        def visit(module):
            if module in done:
                return
            if module in visiting or module not in sources:
                sys.exit(f"Missing module or import cycle at {module}")
            visiting.add(module)
            path = sources[module]
            source = path.read_text(encoding="utf-8")
            for dep in IMPORT.findall(source):
                visit(dep)

            print(f"Checking {path}", flush=True)
            target = Path(output) / path.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            proc = subprocess.run(
                ["lean", "-j1", "-M1950", "-DwarningAsError=true", "-o", target, path],
                check=False,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                env=env,
                text=True,
            )
            if proc.returncode or re.search(r"\b(?:error|warning):", proc.stdout):
                sys.exit(proc.stdout)
            results = REPORT.findall(proc.stdout)
            if len(results) != len(REQUEST.findall(source)):
                sys.exit(f"Unexpected axiom report from {path}\n{proc.stdout}")
            for name, raw in results:
                axioms = {a.strip() for a in raw.split(",") if a.strip()}
                if not axioms <= ALLOWED:
                    sys.exit(f"Unexpected axioms for {name} {sorted(axioms - ALLOWED)}")
                reports[name] = axioms
            visiting.remove(module)
            done.add(module)

        visit("Shapley")
        if set(sources) != done:
            sys.exit(f"Add imports to Shapley.lean for {sorted(set(sources) - done)}")
        main = set(REQUEST.findall(sources["Shapley"].read_text(encoding="utf-8")))
        if not main or not main <= reports.keys():
            sys.exit("Missing axiom reports for principal theorems.")
    for name in sorted(reports):
        print(f"{name}  {', '.join(sorted(reports[name]))}")
    print(
        f"Checked {len(done)} files and audited {len(reports)} distinct declarations."
    )


if __name__ == "__main__":
    check()
