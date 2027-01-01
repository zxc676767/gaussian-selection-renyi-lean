"""Reconstruct the full diagonal certificate. See README for the Lake prerequisites.

The default is a read-only source check. An optional new directory receives the
sources. With --replay, compile there, audit all batches and check reachability.
No precompiled objects, downloads or numerical libraries are used by this script.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess

import make_products17 as products
import make_vectors17 as vectors
from make_samples17 import batch
from make_vectors17 import require, read


WEIGHTS = [f"Fx17CheckW{i:03d}" for i in range(7)]
BATCHES = [f"Fx17Check{i:03d}" for i in range(162)]
FIXED = ["Quad17Data", "Fx17Nat", "Fx17Eight"] + WEIGHTS + BATCHES
BINDINGS = ["Bind17Group", "Bind17Tables", "Bind17Weights"]
CONCLUSIONS = {
    "Diagonal17Conclusion": [
        "bind17_group", "bind17_table_rows", "bind17_weight_rows",
        "diagonal17_rounding", "diagonal17_positive", "diagonal17_endpoints",
        "PriceSolution.diagonal17_exclude"],
    "Diagonal17Unconditional": ["diagonal17_margin_endpoints", "diagonal17_margin"],
    "Diagonal18Full": ["diagonal18_margin", "diagonal18_exact_min", "diagonal18_peak"],
    "Diagonal18Gain": ["diagonal18_gain"],
    "Diagonal18Cells": ["diagonal18_region", "diagonal18_cells", "diagonal18_extension",
                        "diagonal18_cells_gain"],
}
ROUTE = "Probe17EndGraph"
SPECIAL_EOL = {ROUTE, "Diagonal17Unconditional", "Diagonal18Full"}
BASE = {"Grid17Joined", "Word17Connect", "Chunk17Vector", "Fx17Final", "Run18CellRegion",
        "Run18Bonus", "Run18Applications", "Diagonal17Quantitative", "Mathlib", "Lean"}
AUDITS = {k + "Audit": ["Selection." + name for name in vs]
          for k, vs in CONCLUSIONS.items()}
CHECKS = set(AUDITS) | {"CheckWord17", "Word17Audit", "Bind17Audit", "Fx17Audit", ROUTE}
AUTO = products.GENERATED | set(BATCHES) | {"Fx17Audit"} | set(AUDITS)


def fx_names():
    owners = {"Selection.fx17_eight": "Fx17Eight", "Selection.quad17_sites": "Quad17Data",
              "Selection.quad17_moments": "Quad17Data"}
    for weight in (False, True):
        for i in range(28 if weight else 2592):
            if not weight and i % 4 == 0:
                continue
            key = ("w" if weight else "") + f"{i:04d}"
            mod = WEIGHTS[i // 4] if weight else BATCHES[i // 16]
            owners["Selection.fx17_pass_" + key] = mod
            for j in range(8):
                owners[f"Selection.fx17_sub_{key}_{j}"] = mod
    require(len(owners) == 17751, "sample statement count")
    return owners


def stored(name):
    raw = read(name + ".lean")
    if name in SPECIAL_EOL:
        # Restore the original single CRLF at the very end of these files.
        require(raw.endswith(b"\n"), name)
        raw = raw[:-1] + b"\r\n"
    return raw


def sources():
    old, word = vectors.inventory(), products.inventory()
    require(len(set(old) & set(word)) == 50, "vector overlap")
    for name, raw in products.sources():
        digest = sha256(raw).hexdigest()
        require(digest == word[name] == old.get(name, digest), name)
        yield name, raw
    for name, digest in old.items():
        if name not in word:
            raw = stored(name)
            require(sha256(raw).hexdigest() == digest, name)
            yield name, raw
    data = vectors.tables()
    for name in FIXED:
        if name in BATCHES:
            yield name, batch(BATCHES.index(name), data)
        else:
            yield name, stored(name)
    yield "Fx17Audit", products.checks(WEIGHTS + BATCHES, fx_names())
    for name in BINDINGS:
        yield name, stored(name)
    for name in CONCLUSIONS:
        yield name, stored(name)
        key = name + "Audit"
        yield key, products.checks([name], AUDITS[key])
        if name == "Diagonal17Conclusion":
            yield ROUTE, stored(ROUTE)


def manifest(dest=None):
    lines = ["module\tinput\tsha256"]
    hashes = {}
    for name, raw in sources():
        require(name not in hashes and re.fullmatch("[A-Za-z][A-Za-z0-9]*", name), name)
        for mod in re.findall(r"^import (\w+)", raw.decode(), re.M):
            require(mod in BASE or (mod in hashes and mod not in CHECKS), name + " <- " + mod)
        digest = sha256(raw).hexdigest()
        kind = "generated" if name in AUTO else "source"
        lines.append(f"{name}\t{kind}\t{digest}")
        hashes[name] = digest
        if dest:
            with (dest / (name + ".lean")).open("xb") as out:
                out.write(raw)
    require(len(hashes) == 423 and len(CHECKS) == 10, "module count")
    return ("\n".join(lines) + "\n").encode(), hashes


def route(log):
    expected = {"Selection.diagonal17_endpoints": 31961,
                "Selection.PriceSolution.diagonal17_exclude": 31960}
    # Lean wraps long axiom lists at commas, depending on the root name.
    for line in re.sub(r",\s*", ", ", log).splitlines():
        match = re.fullmatch(r"(\S+) \| checked (\d+) required dependencies \| axioms \[(.*)\]", line)
        require(match and expected.pop(match[1], None) == int(match[2]), line)
        require(sorted(match[3].split(", ")) == ["Classical.choice", "Quot.sound", "propext"], line)
    require(not expected, "missing graph checks")


def counts(logs):
    require(logs.keys() == CHECKS, "missing audit files")
    require(products.counts(logs["Word17Audit"], logs["CheckWord17"]) ==
            read("Products17Counts.tsv"), "product reports")
    vectors.report(logs["Bind17Audit"])
    route(logs[ROUTE])
    owners = fx_names()
    seen = products.parse(logs["Fx17Audit"], owners)
    for audit, names in AUDITS.items():
        result = products.parse(logs[audit], names)
        for name in result:
            module = {"Selection.bind17_group": "Bind17Group",
                      "Selection.bind17_table_rows": "Bind17Tables",
                      "Selection.bind17_weight_rows": "Bind17Weights"}.get(name, audit[:-5])
            require(name not in seen, name)
            owners[name] = module
        seen.update(result)
    require(len(seen) == 17768, "audit size")
    entries = {}
    for name, mod in owners.items():
        entries.setdefault(mod, []).append(f"{name}\t{seen[name]}\n")
    lines = ["module\ttheorems\tsha256_of_sorted_name_tab_axioms_lf"]
    for mod in sorted(entries):
        rows = sorted(entries[mod])
        lines.append(f"{mod}\t{len(rows)}\t{sha256(''.join(rows).encode()).hexdigest()}")
    return ("\n".join(lines) + "\n").encode()


def replay(hashes, dest):
    ver = subprocess.check_output(["lean", "--version"]).decode()
    require("version 4.16.0," in ver, ver)
    paths = [str(Path(x).resolve()) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]))
    logs = {}
    for i, (name, digest) in enumerate(hashes.items(), 1):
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
        if name in CHECKS:
            logs[name] = log.read_text("utf8")
        else:
            require(log.stat().st_size == 0, name)
    require(counts(logs) == read("Diagonal17Counts.tsv"), "audit changed")
    print("Lean confirmed the sample, vector, product and conclusion audits and both graph checks.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, help="new directory")
    parser.add_argument("--replay", action="store_true", help="also compile and audit with Lean")
    args = parser.parse_args()
    require(args.output or not args.replay, "--replay requires a new directory")
    dest = args.output.resolve() if args.output else None
    if dest:
        dest.mkdir(exist_ok=False)
    data, hashes = manifest(dest)
    require(data == read("Diagonal17Sources.tsv"), "source manifest mismatch")
    print("Checked 423 sources including 162 sample batches and 115 product rows.", flush=True)
    if args.replay:
        replay(hashes, dest)


if __name__ == "__main__":
    main()
