"""Reproduce all 61,617 product checks from the grid and vector tables.

Run with no arguments to verify the 169 source digests in memory. An optional
new directory receives the exact sources. Under lake env, --replay builds
them there and checks the two axiom reports. Build Grid17Joined and
Word17Connect first. The real sample bounds are a separate step.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess

from make_vectors17 import pages, read, require


PAGES = [f"Word17Page{i:03d}" for i in range(48)]
ROWS = [f"Word17Check{i:03d}" for i in range(115)]
ORDER = (["Word17Core", "Word17Digits"] + PAGES + ["Word17Vectors"] + ROWS +
         ["Word17Audit", "Word17Joined", "CheckWord17"])
GENERATED = set(PAGES + ROWS + ["Word17Audit", "CheckWord17"])
JOINT = ["Selection.word17_grid_closed", "Selection.word17_grid_positive",
         "Selection.word17_rows"]


def row(i):
    k = f"{i:03d}"
    grid = read(f"Grid17Check{k}.lean").decode()
    head = f"def grid17values{k} : List Bound17Triple := ["
    require(grid.count(head) == 1, k)
    body, sep, _ = grid.split(head)[1].partition("]")
    require(sep and len(re.findall(r"\(\d+,\d+,\d+\)", body)) == min(215, 238-i), k)
    start = ("import Word17Vectors\n\nnamespace Selection\nset_option maxHeartbeats 0\n"
             "set_option maxRecDepth 50000\n\n")
    start += f"def word17values{k} : List Word17Triple := [" + body + "]\n\n"
    names = [f"word17_block_{k}_{j:02d}" for j in range(36)]
    for j, name in enumerate(names):
        start += (f"theorem {name} : word17Chunk word17Data {i} word17values{k} "
                  f"{j} = true := by\n  decide +kernel\n\n")
    start += (f"theorem word17_pass_{k} : word17Strip word17Data {i} word17values{k} = true := by\n"
              "  simp only [word17Strip,word17_list,List.all_cons,List.all_nil,Bool.and_self,\n    ")
    return (start + ",\n    ".join(names) + "]\n\nend Selection\n").encode()


def audit_names():
    names = {"Selection.word17_list": "Word17Core"}
    for i, mod in enumerate(ROWS):
        names[f"Selection.word17_pass_{i:03d}"] = mod
        for j in range(36):
            names[f"Selection.word17_block_{i:03d}_{j:02d}"] = mod
    require(len(names) == 4256, "row declarations")
    return names


def checks(imports, keys):
    return ("".join("import " + m + "\n" for m in imports) +
            ("\n" if len(imports) > 1 else "") +
            "".join("#print axioms " + s + "\n" for s in sorted(keys))).encode()


def sources():
    blocks = pages()
    for name in ORDER:
        if name in PAGES:
            data = next(blocks)
        elif name in ROWS:
            data = row(ROWS.index(name))
        elif name == "Word17Audit":
            data = checks(ROWS, audit_names())
        elif name == "CheckWord17":
            data = checks(["Word17Joined"], JOINT)
        else:
            data = read(name + ".lean")
        yield name, data
    require(next(blocks, None) is None, "unexpected page")


def inventory():
    lines = read("Products17Sources.tsv").decode().splitlines()
    require(len(lines) == 170 and lines[0] == "module\tinput\tsha256", "source manifest")
    hashes = {}
    for key, line in zip(ORDER, lines[1:]):
        name, kind, digest = line.split("\t")
        require(name == key and kind == ("generated" if name in GENERATED else "source"), key)
        require(re.fullmatch(r"[0-9a-f]{64}", digest), key)
        hashes[name] = digest
    return hashes


def check(hashes, dest=None):
    for name, data in sources():
        require(sha256(data).hexdigest() == hashes[name], name)
        if dest:
            with (dest / (name + ".lean")).open("xb") as f:
                f.write(data)
    print("Checked 169 sources for 115 rows and 61,617 products.", flush=True)


def parse(log, expected):
    seen = {}
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for k, raw in re.findall(pattern, log):
        require(k in expected and k not in seen, k)
        axioms = {item.strip() for item in raw.split(",") if item.strip()}
        require(axioms <= {"Classical.choice", "Quot.sound", "propext"}, k)
        seen[k] = ",".join(sorted(axioms))
    require(not re.sub(pattern, "", log).strip(), "unexpected diagnostics")
    require(set(seen) == set(expected), "incomplete audit")
    return seen


def counts(rows, joint):
    owners = audit_names()
    seen = parse(rows, owners)
    seen.update(parse(joint, JOINT))
    owners.update({name: "Word17Joined" for name in JOINT})
    lines = ["module\ttheorems\tsha256_of_sorted_name_tab_axioms_lf"]
    for m in ["Word17Core"] + ROWS + ["Word17Joined"]:
        data = sorted(f"{k}\t{seen[k]}\n" for k in seen if owners[k] == m)
        digest = sha256("".join(data).encode()).hexdigest()
        lines.append(f"{m}\t{len(data)}\t{digest}")
    return ("\n".join(lines) + "\n").encode()


def replay(hashes, dest):
    ver = subprocess.check_output(["lean", "--version"]).decode()
    require("version 4.16.0," in ver, ver)
    paths = [str(Path(x).resolve()) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]))
    reports = []
    for i, (name, digest) in enumerate(hashes.items(), 1):
        print(i, name, flush=True)
        path = dest / (name + ".lean")
        require(sha256(path.read_bytes()).hexdigest() == digest, name)
        audit = name in ("Word17Audit", "CheckWord17")
        args = ["lean", "-j2", "-DwarningAsError=true"]
        if not audit:
            args += ["-o", name + ".olean"]
        log = dest / (name + ".log")
        with log.open("xb") as out:
            subprocess.run(args + [path.name], cwd=dest, env=env,
                           stdout=out, stderr=subprocess.STDOUT, check=True)
        require(sha256(path.read_bytes()).hexdigest() == digest, name)
        if audit:
            reports.append(log.read_text("utf8"))
        else:
            require(log.stat().st_size == 0, name)
    require(counts(*reports) == read("Products17Counts.tsv"), "audit changed")
    print("Lean confirmed the row and join audits.")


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
    check(hashes, dest)
    if args.replay:
        replay(hashes, dest)


if __name__ == "__main__":
    main()
