"""Recreate the first 104 CDF batches, check all source digests and optionally
ask Lean to replay the proofs, the axiom audit and the dependency test.

Run with no arguments to check the sources in memory. With --replay, run
under lake env after building Fx17Final. No numerical integration is needed
to reconstruct a file. The input is the same table used for vector packing.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess

from make_vectors17 import read, require, tables

DATA = [f"Bind17Data{i}" for i in range(6)] + ["Bind17Code"]
BATCHES = [f"Fx17Check{i:03d}" for i in range(104)]
BRIDGE = ["Bind17Group", "Sample18Range", "Sample18Real"]
CHECKS = ["Sample18Audit", "Sample18Reach"]
ORDER = DATA + BATCHES + BRIDGE + CHECKS


def row(j, values):
    tag = f"{j:04d}"
    vs = f"fx17sample{tag}"
    block = f"fx17Block {j} {vs}"
    groups = ["  " + ",".join(map(str, values[i:i+4])) for i in range(0, 64, 4)]
    lines = [f"def {vs} : List ℕ := [", ",\n".join(groups) + "]", ""]
    proofs = [f"fx17_sub_{tag}_{i}" for i in range(8)]
    for i, name in enumerate(proofs):
        lines.append(f"theorem {name} : {block} {i} = true := by decide +kernel")
    lines += ["", f"theorem fx17_pass_{tag} : fx17Row {j} {vs} = true :=",
              f"  fx17_eight ({block})", "    " + " ".join(proofs[:4]),
              "    " + " ".join(proofs[4:]), ""]
    return "\n".join(lines)


def batch(k, data):
    start = ("import Fx17Eight\n\nnamespace Selection\n"
             "set_option maxHeartbeats 0\nset_option maxRecDepth 60000\n\n")
    body = [row(j, data[f"c{j}"]) for j in range(16*k, 16*k+16) if j % 4]
    require(len(body) == 12, str(k))
    return (start + "\n".join(body) + "\nend Selection\n").encode()


def inventory():
    lines = read("Samples17Sources.tsv").decode().splitlines()
    require(lines[0] == "module\tinput\tsha256", "manifest header")
    require(len(lines) == len(ORDER) + 1, "manifest length")
    hashes = {}
    for line, key in zip(lines[1:], ORDER):
        name, kind, digest = line.split("\t")
        generated = name in BATCHES or name == "Sample18Audit"
        require(name == key and kind == ("generated" if generated else "source"), key)
        require(re.fullmatch(r"[0-9a-f]{64}", digest), key)
        hashes[name] = digest
    return hashes


def check(hashes, output=None):
    data = tables()
    names = {}
    for name, expected in hashes.items():
        if name in BATCHES:
            body = batch(BATCHES.index(name), data)
        elif name == "Sample18Audit":
            lines = ["import " + k for k in BATCHES + BRIDGE] + [""]
            lines += ["#print axioms " + k for k in sorted(names)]
            body = ("\n".join(lines) + "\n").encode()
        else:
            body = read(name + ".lean")
            if name == "Sample18Real":
                # The original checked file ends with a single CRLF.
                require(body.endswith(b"\n"), name)
                body = body[:-1] + b"\r\n"
        require(sha256(body).hexdigest() == expected, "digest mismatch for " + name)
        if name in BATCHES + BRIDGE:
            for line in body.decode().splitlines():
                if line.startswith("theorem "):
                    key = "Selection." + line.split()[1]
                    require(key not in names, key)
                    names[key] = name
        if output:
            with (output / (name + ".lean")).open("xb") as f:
                f.write(body)
    require(len(names) == 11237, "theorem count")
    print("Source digests match for all 116 files and 11,237 theorem names.", flush=True)
    return names


def counts(names, log):
    seen = {}
    for name, content in re.findall(
            r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
        require(name in names and name not in seen, name)
        axioms = {x.strip() for x in content.split(",") if x.strip()}
        require(axioms <= {"Classical.choice", "Quot.sound", "propext"}, name)
        seen[name] = ",".join(sorted(axioms))
    require(names.keys() == seen.keys(), "incomplete axiom audit")
    require(not any(x in log for x in ("sorryAx", "error:", "warning:")), "diagnostics")
    rows = ["module\ttheorems\tsha256_of_sorted_name_tab_axioms_lf"]
    for m in BATCHES + BRIDGE:
        entries = sorted(f"{s}\t{seen[s]}\n" for s in seen if names[s] == m)
        require(len(entries) == (108 if m in BATCHES else 3 if m == "Sample18Real" else 1), m)
        digest = sha256("".join(entries).encode()).hexdigest()
        rows.append(f"{m}\t{len(entries)}\t{digest}")
    return ("\n".join(rows) + "\n").encode()


def report(names, log, reach):
    require(counts(names, log) == read("Samples17Counts.tsv"), "axiom audit changed")
    require(reach.strip() == "Selection.sample18_real | rows 1248 | blocks 9984 | "
            "support 11 | axioms [propext, Classical.choice, Quot.sound]", "dependency audit")
    print("Lean audit passed for all 11,237 theorems and 11,243 dependency checks.")


def replay(hashes, dest, names):
    ver = subprocess.check_output(["lean", "--version"]).decode()
    require("version 4.16.0," in ver, ver)
    paths = [str(Path(x).resolve()) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]))
    for i, (name, digest) in enumerate(hashes.items(), start=1):
        print(i, name, flush=True)
        path = dest / (name + ".lean")
        require(sha256(path.read_bytes()).hexdigest() == digest, name)
        args = ["lean", "-j2", "-DwarningAsError=true"]
        if name not in CHECKS:
            args += ["-o", name + ".olean"]
        log = dest / (name + ".log")
        with log.open("xb") as out:
            subprocess.run(args + [path.name], cwd=dest, env=env,
                           stdout=out, stderr=subprocess.STDOUT, check=True)
        require(sha256(path.read_bytes()).hexdigest() == digest, name)
        if name not in CHECKS:
            require(log.stat().st_size == 0, name)
    report(names, *( (dest / (k + ".log")).read_text("utf8") for k in CHECKS ))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, help="new directory")
    parser.add_argument("--replay", action="store_true", help="also compile and audit with Lean")
    args = parser.parse_args()
    require(args.output or not args.replay, "--replay requires a new directory")
    dest = args.output.resolve() if args.output else None
    if dest:
        dest.mkdir(exist_ok=False)
    hashes = inventory()
    names = check(hashes, dest)
    if args.replay:
        replay(hashes, dest, names)


if __name__ == "__main__":
    main()
