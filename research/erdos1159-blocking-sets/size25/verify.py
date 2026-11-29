"""Generate all anchored instances, solve the exact capacity model, check positives directly."""

from itertools import combinations_with_replacement
from hashlib import sha256
from subprocess import run
from anchors import anchors
from via_pgl import anchors as independent_margins
from controls import samples, assess
import argparse

REFERENCE = {
    2: (45, 808735, "4c415752fea37b536f93fdd3b5339ea67bcfa3bec52a6f0dd0d4fc25f3f01920"),
    3: (
        210,
        14248040,
        "c51683d7e38c21977ef2cf0ee99c69fe52aa8121b5b47bf49395a2cfc44ca1b6",
    ),
    4: (
        4186,
        440187594,
        "1ca88ca5c23ea8ed06525d49f1723875f2f4b1699c58288d176f5e880dd4c676",
    ),
}


def solve(engine, size, cap, instances):
    text = "".join(" ".join(map(str, rx + ry)) + "\n" for rx, ry in instances)
    proc = run(
        [engine, str(size), str(cap)],
        input=text,
        capture_output=True,
        text=True,
        check=True,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(instances)
    return lines


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("engine")
    ap.add_argument(
        "--secant", type=int, choices=(2, 3, 4), help="check one secant class only"
    )
    args = ap.parse_args()
    for size, cap, r, instance in samples():
        w = solve(args.engine, size, cap, [instance])[0].split()
        assert w[0] == "SAT" and len(w) == 4
        mask = (int(w[2]) << 64) | int(w[3])
        hist = assess(*instance, size, cap, mask)
        print(
            "positive control size",
            size,
            "secant",
            r,
            "all-line histogram",
            hist,
            flush=True,
        )
    classes = anchors()
    assert classes == independent_margins()
    for r, profiles in classes.items():
        if args.secant and r != args.secant:
            continue
        pairs = list(combinations_with_replacement(profiles, 2))
        digest = sha256()
        nodes = 0
        done = 0
        # Modest batches give partial progress and let a found witness surface promptly.
        for start in range(0, len(pairs), 50):
            batch = pairs[start : start + 50]
            for (rx, ry), ans in zip(batch, solve(args.engine, 25, 4, batch)):
                status, n, *rest = ans.split()
                nodes += int(n)
                if status == "SAT":
                    assert len(rest) == 2
                    mask = (int(rest[0]) << 64) | int(rest[1])
                    print(
                        "SIZE-25 WITNESS",
                        rx,
                        ry,
                        mask,
                        assess(rx, ry, 25, 4, mask),
                        flush=True,
                    )
                    raise SystemExit(
                        "A directly verified cap-four witness contradicts the exclusion."
                    )
                assert status == "UNSAT" and not rest
                digest.update(bytes(rx + ry))
                digest.update((ans + "\n").encode())
                done += 1
        assert (done, nodes, digest.hexdigest()) == REFERENCE[r]
        print(
            "secant",
            r,
            "profiles",
            len(profiles),
            "pairs excluded",
            done,
            "nodes",
            nodes,
            "sha256",
            digest.hexdigest(),
            flush=True,
        )
    if args.secant is None:
        print("No size-25 cap-four blocker in PG(2,13).")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    main()
