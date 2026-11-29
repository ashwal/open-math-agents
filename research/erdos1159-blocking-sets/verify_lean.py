"""Rebuild the research proofs and audit their axioms against the pinned conjecture."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MODULES = ["Blocking1159", "BlockingFourOrder13", "BlockingFourDefectGrowth",
           "BlockingFourBoundary34", "SideWeight34", "CapFive", "Sporadic21", "NestedCapFive"]
AUDIT = {
    "OMA.BlockingCharts": [
        "root_tangent_equivalence", "chosen_chart_iff", "completion_count",
        "forced_reconstruction", "root_prescribed_relaxed", "completion_iff",
        "minimum_completion", "slack_completion", "optimal_cap",
    ],
    "BlockingFour": [
        "defect_identity", "tangent_exists", "defect_gap", "sharpened_band", "order13_band",
        "order13_refined", "order13_final", "strict_gap", "residue_defect_bound",
        "positive_defect_growth", "reconstruct34", "residue_iff34",
        "side_pencils34", "exceptional34", "sideWeight34_sum",
    ],
    "PG13Certificates": ["coordinate_count", "correct_inverses", "singer_certificate",
                         "split_certificate", "homology_certificate"],
    "PG13Certificates.Sporadic": ["blocking", "homology", "split", "singer", "nested_bounds"],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def output(command, cwd):
    return subprocess.check_output(command, text=True, cwd=cwd).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    if output(["git", "rev-parse", "HEAD"], fc) != PIN:
        raise SystemExit("Expected formal-conjectures at " + PIN)
    subprocess.run(["lake", "build", "FormalConjectures.ErdosProblems.«1159»"], cwd=fc, check=True)
    lean = output(["lake", "env", "which", "lean"], fc)
    entries = output(["lake", "env", "printenv", "LEAN_PATH"], fc).split(os.pathsep)
    entries = [str((fc / p).resolve()) for p in entries if p]
    sources = Path(__file__).resolve().parent
    names = [f"{ns}.{name}" for ns, theorems in AUDIT.items() for name in theorems]
    with tempfile.TemporaryDirectory(prefix="erdos1159-replay-") as scratch:
        build = Path(scratch)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([scratch, *entries])}
        for name in MODULES:
            shutil.copyfile(sources / f"{name}.lean", build / f"{name}.lean")
            subprocess.run([lean, "-o", f"{name}.olean", f"{name}.lean"], cwd=build, env=env, check=True)
        audit = build / "Audit.lean"
        audit.write_text("import Blocking1159\nimport BlockingFourDefectGrowth\n"
                         "import BlockingFourBoundary34\nimport SideWeight34\nimport NestedCapFive\n"
                         + "".join(f"#print axioms {name}\n" for name in names))
        log = subprocess.check_output([lean, audit.name], cwd=build, env=env, text=True)
        print(log, end="")
        matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
        axiom_free = set(re.findall(r"'([^']+)' does not depend on any axioms", log))
        if {name for name, _ in matches} | axiom_free != set(names):
            raise SystemExit("Audit did not report every theorem")
        if any(name not in axiom_free for name in names if name.startswith("PG13Certificates.")):
            raise SystemExit("A coordinate certificate acquired an axiom")
        for name, axioms in matches:
            if set(axioms.split(", ")) - ALLOWED:
                raise SystemExit("Unexpected axiom in " + name)
        print(f"Verified {len(names)} theorem audits.")


if __name__ == "__main__":
    main()
