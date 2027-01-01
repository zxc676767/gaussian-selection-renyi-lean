"""Reconstruct the 48 literal pages and check all published source hashes.

Run without arguments for a read-only check. Pass a new output directory
to materialize the standalone source set. With --replay, run inside
'lake env' after building the three dependencies listed in the README.
Python supplies literals only. Lean checks their mathematical meaning.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
SLOTS = 28 * 64
SCALE = 10**36
FAMILIES = (("x", 115), ("nx", 115), ("nz", 238),
            ("z", 238), ("y", 215), ("ny", 215))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(name):
    path = HERE / name
    require(path.is_file() and not path.is_symlink(), name)
    # Restore the LF source bytes on CRLF checkouts.
    return path.read_bytes().replace(b"\r\n", b"\n")


def inventory():
    lines = read("Vectors17Sources.tsv").decode().splitlines()
    require(lines[0] == "module\tinput\tsha256", "manifest header")
    hashes = {}
    for line in lines[1:]:
        name, kind, digest = line.split("\t")
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name) and name not in hashes, name)
        require(re.fullmatch(r"[0-9a-f]{64}", digest), name)
        require(kind == ("generated" if name.startswith("Word17Page") else "source"), name)
        hashes[name] = digest
    require(len(hashes) == 117, "module count")
    return hashes


def tables():
    data = {}
    for k in range(6):
        body = read(f"Bind17Data{k}.lean").decode()
        for key, digits in re.findall(r"def bind17([cw]\d+) : List ℕ := \[([^\]]*)\]", body):
            require(key not in data, key)
            row = tuple(map(int, re.findall(r"\d+", digits)))
            require(len(row) == 64 and all(0 <= x <= SCALE for x in row), key)
            data[key] = row
    keys = {f"c{i}" for i in range(2592) if i % 4} | {f"w{k}" for k in range(28)}
    require(data.keys() == keys, "sample and weight addresses")
    return data


def packed(data, family, i):
    left = family in ("x", "nx", "nz")
    shift = 4*i - (86 if "z" in family else 43)
    if family.startswith("n"):
        shift = -shift
    digits = []
    for k in range(28):
        c = 2592 - 192*k - shift
        row = data[f"c{abs(c)}"] if abs(c) < 2592 else (0,)*64
        weights = data[f"w{k}"]
        for j in range(64):
            val = row[j] if c > 0 else SCALE - row[63-j]
            digits.append(val * weights[j] if left else val)
    require(len(digits) == SLOTS and max(digits) < 1 << 384, "packed digit")
    if left:
        digits.reverse()
    return "".join(f"{x:096x}" for x in digits).lstrip("0") or "0"


def pages():
    data = tables()
    start = "import Word17Digits\n\nnamespace Selection\nset_option maxHeartbeats 0\n\n"
    terms = []
    count = 0
    for family, length in FAMILIES:
        for i in range(length):
            value = packed(data, family, i)
            name = f"word17{family}Data{i:03d}"
            terms.append(f'def {name} : ℕ := word17% "{value}"\n')
            count += 1
            if len(terms) == 24 or count == 1136:
                yield (start + "\n".join(terms) + "\nend Selection\n").encode()
                terms.clear()
    require(count == 1136 and not terms, "vector count")


def check(source, output):
    gen = pages()
    cnt = 0
    for name, expected in source.items():
        if name.startswith("Word17Page"):
            require(name == f"Word17Page{cnt:03d}", name)
            block = next(gen)
            cnt += 1
        else:
            block = read(name + ".lean")
        require(sha256(block).hexdigest() == expected, "digest mismatch for " + name)
        if output:
            with (output / (name + ".lean")).open("xb") as f:
                f.write(block)
    require(cnt == 48 and next(gen, None) is None, "page count")
    print("Source digests match for 117 files, including 48 regenerated pages.", flush=True)


def report(log):
    rows = read("Vectors17.tsv").decode().splitlines()
    expected = {}
    for row in rows[1:]:
        name, module, line, axioms = row.split("\t")
        require(name not in expected, name)
        expected[name] = set(axioms.split(", ")) if axioms else set()
    seen = {}
    for name, content in re.findall(
            r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log):
        require(name not in seen, name)
        seen[name] = {x.strip() for x in content.split(",") if x.strip()}
        require(seen[name] <= {"Classical.choice", "Quot.sound", "propext"}, name)
    require(len(seen) == 5691 and seen == expected, "incomplete or different audit")
    require(not any(x in log for x in ("sorryAx", "error:", "warning:")), "diagnostics")
    print("Lean audit passed for all 5,691 declarations.")


def replay(source, dest):
    ver = subprocess.check_output(["lean", "--version"]).decode()
    require("version 4.16.0," in ver, ver)
    paths = [str(Path(x).resolve()) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]))
    for i, (name, digest) in enumerate(source.items(), start=1):
        print(i, name, flush=True)
        path = dest / (name + ".lean")
        require(sha256(path.read_bytes()).hexdigest() == digest, name)
        args = ["lean", "-j2", "-DwarningAsError=true"]
        audit = name == "Bind17Audit"
        if not audit:
            args += ["-o", name + ".olean"]
        with (dest / (name + ".log")).open("xb") as out:
            subprocess.run(args + [path.name], cwd=dest, env=env,
                           stdout=out, stderr=subprocess.STDOUT, check=True)
        require(sha256(path.read_bytes()).hexdigest() == digest, name)
        if audit:
            report((dest / (name + ".log")).read_text("utf8"))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, help="new directory")
    parser.add_argument("--replay", action="store_true", help="also compile and audit with Lean")
    args = parser.parse_args()
    require(args.output or not args.replay, "--replay requires a new directory")
    dest = args.output.resolve() if args.output else None
    if dest:
        dest.mkdir(exist_ok=False)
    source = inventory()
    check(source, dest)
    if args.replay:
        replay(source, dest)


if __name__ == "__main__":
    main()

