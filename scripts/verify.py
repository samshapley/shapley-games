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
REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)$",
    re.MULTILINE,
)


def parse_reports(source, output, path):
    """Pair every request with its result. A theorem can use no axioms."""
    requested = REQUEST.findall(source)
    results = REPORT.findall(output)
    if len(results) != len(requested):
        sys.exit(f"Unexpected axiom report from {path}\n{output}")
    for request, (name, raw) in zip(requested, results, strict=True):
        if request != name and not name.endswith("." + request):
            sys.exit(f"Requested {request} in {path}, received {name}")
        axioms = {a.strip() for a in raw.split(",") if a.strip()}
        if not axioms <= ALLOWED:
            sys.exit(f"Unexpected axioms for {name} {sorted(axioms - ALLOWED)}")
        yield name, axioms


def run_lean(args, env, source=None):
    proc = subprocess.run(
        ["lean", "-j1", "-M1950", "-DwarningAsError=true", *args],
        input=source,
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        env=env,
        text=True,
    )
    if proc.returncode or re.search(r"\b(?:error|warning):", proc.stdout):
        sys.exit(proc.stdout or f"Lean exited with status {proc.returncode}")
    return proc.stdout


def audit_dependencies(modules, env):
    """Load private and public declarations for every local module."""
    source = Path("scripts/Audit.lean").read_text(encoding="utf-8")
    imports = "".join(f"import all {name}\n" for name in sorted(modules))
    if source.count("import Shapley\n") != 1:
        sys.exit("Expected exactly one project import in the audit source.")
    code = source.replace("import Shapley\n", imports)
    report = run_lean(["--stdin"], env, code)
    if not (
        re.search(r"Checked dependencies of all [1-9]\d* project declarations\.", report)
        and f"across {len(modules)} project modules." in report
    ):
        sys.exit(f"Whole-project audit did not cover the expected modules.\n{report}")
    print(report.strip(), flush=True)


def replay(modules, env):
    """Replay each new declaration against its file's imports using Lean's kernel."""
    print("Replaying project modules with leanchecker", flush=True)
    proc = subprocess.run(
        ["leanchecker", "--verbose", "Shapley"],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        env=env,
        check=False,
    )
    names = re.findall(r"^replaying (\S+)\s*$", proc.stdout, re.MULTILINE)
    if proc.returncode or set(names) != modules or len(names) != len(modules):
        sys.exit(f"Kernel replay failed or covered unexpected modules.\n{proc.stdout}")
    print(f"Replayed all {len(names)} project modules.")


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
        # Ignore stale copies from a prior lake build of this project.
        local = (ROOT / ".lake/build/lib/lean").resolve()
        paths = [
            p
            for p in env["LEAN_PATH"].split(os.pathsep)
            if p and Path(p).resolve() != local
        ]
        env["LEAN_PATH"] = os.pathsep.join([output, *paths])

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
            output_text = run_lean(["-o", target, path], env)
            for name, axioms in parse_reports(source, output_text, path):
                if name in reports and reports[name] != axioms:
                    sys.exit(f"Inconsistent axiom reports for {name}")
                reports[name] = axioms
            visiting.remove(module)
            done.add(module)

        visit("Shapley")
        if set(sources) != done:
            sys.exit(f"Add imports to Shapley.lean for {sorted(set(sources) - done)}")
        main = set(REQUEST.findall(sources["Shapley"].read_text(encoding="utf-8")))
        if not main or not main <= reports.keys():
            sys.exit("Missing axiom reports for principal theorems.")
        audit_dependencies(done, env)
        replay(done, env)
    for name in sorted(reports):
        dependencies = ", ".join(sorted(reports[name])) or "no axioms"
        print(f"{name}  {dependencies}")
    print(f"Compiled {len(done)} files. Listed {len(reports)} distinct axiom reports.")


if __name__ == "__main__":
    check()
