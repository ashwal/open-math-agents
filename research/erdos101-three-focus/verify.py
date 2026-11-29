"""Replay both versions of the reduction with the pinned Lean toolchain on PATH."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("formal_conjectures", type=Path)
parser.add_argument("repaired_reduction", type=Path)
parser.add_argument("unchanged_h1", type=Path)
parser.add_argument("two_focus_h1", type=Path)
parser.add_argument("--growth-inputs", nargs=2, type=Path, metavar=("SPHERES", "RAINBOW"),
                    help="also replay the growing-degree theorem from its two pinned inputs")
parser.add_argument("--rate-input", type=Path, metavar="PR1641",
                    help="replay the near-linear rate, including the theorem for every large size")
args = parser.parse_args()
if args.rate_input and not args.growth_inputs:
    parser.error("--rate-input also requires --growth-inputs")
research = Path(__file__).resolve().parent
reductions = research.parents[1] / "reductions"
fc = args.formal_conjectures.resolve()
problem = "Erdos101.erdos_101."
last = "R4.H2.R1.H2.R1"


def checked_file(path, expected):
    data = path.read_bytes()
    actual = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if actual != expected:
        raise ValueError(f"{path} has Git blob {actual}, expected {expected}")
    return path


def run(*cmd, **kwargs):
    return subprocess.check_output(cmd, text=True, **kwargs).strip()


pin = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
if run("git", "rev-parse", "HEAD", cwd=fc) != pin:
    raise ValueError(f"formal-conjectures must be at {pin}")
lean = shutil.which("lean")
if lean is None or "version 4.33.1" not in run(lean, "--version", cwd=fc):
    raise ValueError("Set PATH to Lean 4.33.1 and its matching lake")
if args.rate_input:
    subprocess.run(["lake", "build", "FormalConjectures.ErdosProblems.«588»"], cwd=fc, check=True)
project_paths = [
    str((fc / item).resolve()) for item in
    run("lake", "env", "printenv", "LEAN_PATH", cwd=fc).split(os.pathsep) if item
]
original = checked_file(reductions / (problem + last + ".lean"),
                        "80f75a213c8073fd189e6ffe1928557f24f912a7")
repaired = checked_file(args.repaired_reduction.resolve(), "a4543f70ea23e1a0f469e08b9d260fb3cbd4f6df")
h1 = checked_file(args.unchanged_h1.resolve(), "4d98343042d16234b97d7475248a10e60d78fbf9")
rainbow_h1 = checked_file(reductions.parent / "proofs" / (problem + "R4.H1.lean"),
                          "d54aec93cf09c7f8f4ee9e2ad4b9c3c8e057bcfc")
two_focus_h1 = checked_file(args.two_focus_h1.resolve(), "488801734f9c94fc7098792ee4851fcba64966a2")


def module(suffix):
    return "OMAReductions/R_" + (problem + suffix).replace(".", "_")


with tempfile.TemporaryDirectory() as directory:
    build = Path(directory)
    common = build / "common"

    def compile_file(destination, name, source):
        path = destination / (name + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, path)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(
            dict.fromkeys([str(destination), str(common), *project_paths]))}
        subprocess.run([lean, "-o", name + ".olean", name + ".lean"],
                       cwd=destination, env=env, check=True)

    for suffix in ("R4", "R4.H2.R1", "R1", "R1.H1.R4", "R5"):
        compile_file(common, module(suffix), reductions / (problem + suffix + ".lean"))
    for name in ("Focus", "Density", "Third"):
        compile_file(common, name, research / (name + ".lean"))
    for label, source in (("original", original), ("repaired", repaired)):
        dest = build / label
        # Lean resolves a module prefix to one directory. Give each version a
        # complete OMAReductions directory with the same immutable ancestors.
        shutil.copytree(common, dest, copy_function=os.link)
        compile_file(dest, module(last), source)
        if label == "original":
            names = ("ThreeFocusRefutation", "GeneralFocus", "AbsoluteDegree")
            if args.growth_inputs:
                spheres, rainbow = args.growth_inputs
                compile_file(dest, "Inputs/Spheres",
                             checked_file(spheres, "8708b18205fe589bc8244db613909e5a8e253eed"))
                compile_file(dest, "Inputs/Rainbow",
                             checked_file(rainbow, "bc91dff65d0662de4f0326a70441fb99dcd407bf"))
                names += ("GrowingThreeFocus",)
                if args.rate_input:
                    official = checked_file(args.rate_input,
                                            "c0307a3653d3b898b4880208e70b49fac0ee9ccc")
                    compile_file(dest, "Official1641", official)
                    names += ("NearLinearDegree", "PrescribedSize")
        else:
            compile_file(dest, "Unchanged51305", h1)
            for number, submitted in ((42326, rainbow_h1), (47262, two_focus_h1)):
                body = submitted.read_text()
                declaration = "theorem OMA.solution :"
                if body.count(declaration) != 1:
                    raise ValueError(f"Unexpected proof declaration in PR {number}")
                unique = build / f"source-{number}.lean"
                unique.write_text(body.replace(declaration, f"theorem OMA.from{number} :"))
                compile_file(dest, f"Prior{number}", unique)
            names = ("RepairedEquivalence", "Bridge", "RootReverse", "RootEquivalence")
        for name in names:
            compile_file(dest, name, research / (name + ".lean"))
