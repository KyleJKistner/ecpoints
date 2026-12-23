from argparse import ArgumentParser
from hashlib import sha256
import json
import lzma
import mmap
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import Request, urlopen
import zlib

MAIN = "MRField.mazurRubinQuestionA"
AXIOMS = {"propext": 13, "Classical.choice": 18, "Quot.sound": 41}
PROOF_SHA256 = "2a29ad42834da7d855c1d645727b68141d38c2db56d75463b3d0efbb501698cf"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def formula(prefix, declarations):
    names, levels, terms = {0: ""}, {0: "0"}, {}
    for row in map(json.loads, prefix.splitlines()):
        if "in" in row:
            p = row.get("str") or row["num"]
            base = names[p["pre"]]
            part = p["str"] if "str" in p else str(p["i"])
            names[row["in"]] = (base + "." if base else "") + part
        if "il" in row:
            i = row["il"]
            levels[i] = names[row["param"]] if "param" in row else levels[row["succ"]] + "+1"
        if "ie" in row:
            terms[row.pop("ie")] = row

    def match(i, pattern, scope=()):
        if pattern is ...:
            return
        term = terms[i]
        error = f"Unexpected expression at {i}"
        if isinstance(pattern, int):
            require(term == {"natVal": str(pattern)}, error)
        elif isinstance(pattern, str):
            if pattern in scope:
                require(term == {"bvar": scope.index(pattern)}, error)
            elif pattern.startswith("Sort "):
                require("sort" in term and levels[term["sort"]] == pattern[5:], error)
            else:
                require("const" in term and names[term["const"]["name"]] == pattern, error)
        elif pattern[0] in ("forallE", "lam"):
            tag, label, domain, body = pattern
            require(tag in term, error)
            match(term[tag]["type"], domain, scope)
            match(term[tag]["body"], body, (label,) + scope)
        else:
            for arg in reversed(pattern[1:]):
                require("app" in term, error)
                match(term["app"]["arg"], arg, scope)
                term = terms[term["app"]["fn"]]
            head = pattern[0]
            if head in scope:
                require(term == {"bvar": scope.index(head)}, error)
            else:
                require("const" in term and names[term["const"]["name"]] == head, error)

    def bind(tag, variables, result):
        for label, domain in reversed(variables):
            result = (tag, label, domain, result)
        return result

    prop, typ, sort = "Sort 0", "Sort 0+1", "Sort u"
    match(AXIOMS["propext"], bind("forallE", [("a", prop), ("b", prop), ("h", ("Iff", "a", "b"))],
                                  ("Eq", prop, "a", "b")))
    match(AXIOMS["Classical.choice"], bind("forallE", [("T", sort), ("h", ("Nonempty", "T"))], "T"))
    rel = bind("forallE", [("x", "T"), ("y", "T")], prop)
    match(AXIOMS["Quot.sound"], bind("forallE", [("T", sort), ("r", rel), ("a", "T"), ("b", "T"),
                             ("h", ("r", "a", "b"))], ("Eq", ("Quot", "T", "r"),
                             ("Quot.mk", "T", "r", "a"), ("Quot.mk", "T", "r", "b"))))

    field = [("K", typ), ("F", ("Field", "K"))]
    number_field = field + [("N", ("NumberField", "K", "F"))]
    closure = ("AlgebraicClosure", "K", "F")
    ext = ("MRField.Ext", "K", "F")
    carrier = ("Subtype", closure, ("lam", "x", closure, ("Membership.mem", closure, ext, ..., "L", "x")))
    definitions = declarations
    match(definitions["MRField.Ext"]["value"], bind("lam", field,
          ("IntermediateField", "K", closure, "F", ..., ...)))
    cyclic = ("And", ("FiniteDimensional", "K", carrier, ..., ..., ...),
              ("And", ("IsGalois", "K", "F", carrier, ..., ...),
               ("And", ("IsCyclic", ("AlgEquiv", "K", carrier, carrier, ..., ..., ..., ..., ...), ...),
                ("Eq", "Nat", ("Module.finrank", "K", carrier, ..., ..., ...), "d"))))
    match(definitions["MRField.Cyclic"]["value"], bind("lam", field + [("d", "Nat"), ("L", ext)], cyclic))
    match(definitions["MRField.conductor"]["value"], bind("lam", number_field + [("L", ext)],
          ("DFunLike.coe", ..., ..., ..., ..., ("Ideal.absNorm", ..., ..., ..., ...),
           ("MRField.condIdeal", "K", "F", "N", "L"))))

    match(definitions["Nat.Prime"]["value"], ("lam", "p", "Nat",
          ("Irreducible", "Nat", "Nat.instMonoid", "p")))
    match(definitions["Function.Bijective"]["value"], bind("lam",
          [("U", "Sort u₁"), ("V", "Sort u₂"), ("f", ("forallE", "x", "U", "V"))],
          ("And", ("Function.Injective", "U", "V", "f"), ("Function.Surjective", "U", "V", "f"))))
    match(definitions["Set.ncard"]["value"], bind("lam", [("T", "Sort u_1+1"), ("s", ("Set", "T"))],
          ("ENat.toNat", ("Set.encard", "T", "s"))))
    match(definitions["Filter.Tendsto"]["value"], bind("lam",
          [("U", "Sort u_1+1"), ("V", "Sort u_2+1"), ("f", ("forallE", "x", "U", "V")),
           ("l", ("Filter", "U")), ("r", ("Filter", "V"))],
          ("LE.le", ("Filter", "V"), ..., ("Filter.map", "U", "V", "f", "l"), "r")))

    variety = ("SAV.AbVar", "K", "F")
    scheme = ("SAV.AbVar.sch", "K", "F", "A")
    ring_r = [("r", ("CommRing", "R")), ("j", ("Algebra", "K", "R", ..., ...))]
    ring_s = [("s", ("CommRing", "S")), ("k", ("Algebra", "K", "S", ..., ...))]
    spec_r, spec_s = ("SAV.spec", "K", "R", "F", "r", "j"), ("SAV.spec", "K", "S", "F", "s", "k")
    point_r = ("SAV.AbVar.Point", "K", "F", "A", "R", "r", "j")
    point_s = ("SAV.AbVar.Point", "K", "F", "A", "S", "s", "k")
    match(definitions["SAV.AbVar.Point"]["value"], bind("lam", field + [("A", variety), ("R", typ)] + ring_r,
          ("Additive", ("Quiver.Hom", ..., ..., spec_r, scheme))))
    map_args = field + [("R", typ), ("S", typ)] + ring_r + ring_s + [
        ("A", variety), ("f", ("AlgHom", "K", "R", "S", ..., ..., ..., "j", "k"))]
    arrow = ("SAV.specMap", "K", "F", "R", "S", "r", "j", "s", "k", "f")
    point = ("DFunLike.coe", ..., ..., ..., ..., ("Additive.toMul", ...), "P")
    composite = ("CategoryTheory.CategoryStruct.comp", ..., ..., spec_s, spec_r, scheme, arrow, point)
    fn = ("lam", "P", point_r, ("DFunLike.coe", ..., ..., ..., ..., ("Additive.ofMul", ...), composite))
    match(definitions["SAV.AbVar.map"]["value"], bind("lam", map_args,
          ("AddMonoidHom.mk", point_r, point_s, ..., ..., ("ZeroHom.mk", point_r, point_s, ..., ..., fn, ...), ...)))

    assumptions = number_field + [
        ("A", variety), ("p", "Nat"), ("m", "Nat"),
        ("prime", ("Nat.Prime", "p")),
        ("odd", ("LT.lt", "Nat", "instLTNat", ("OfNat.ofNat", "Nat", 2, ...), "p")),
        ("positive", ("LT.lt", "Nat", "instLTNat", ("OfNat.ofNat", "Nat", 0, ...), "m"))]
    degree = ("HPow.hPow", "Nat", "Nat", "Nat", ..., "p", "m")
    kind = ("MRField.Cyclic", "K", "F", degree, "L")
    conductor = ("MRField.conductor", "K", "F", "N", "L")
    cutoff = ("LE.le", "Real", "Real.instLE", ("Nat.cast", "Real", "Real.instNatCast", conductor), "X")
    inclusion = ("IsScalarTower.toAlgHom", "K", "K", carrier, ..., ..., ..., ..., ..., ..., ...)
    point_map = ("SAV.AbVar.map", "K", "F", "K", carrier, ..., ..., ..., ..., "A", inclusion)
    bijective = ("Function.Bijective", ("SAV.AbVar.Point", "K", "F", "A", "K", ..., ...),
                 ("SAV.AbVar.Point", "K", "F", "A", carrier, ..., ...),
                 ("DFunLike.coe", ..., ..., ..., ..., point_map))

    def count(condition):
        family = ("Set.ofPred", ext, ("lam", "L", ext, condition))
        return ("Nat.cast", "Real", "Real.instNatCast", ("Set.ncard", ext, family))

    numerator = count(("And", kind, ("And", cutoff, bijective)))
    denominator = count(("And", kind, cutoff))
    ratio = ("HDiv.hDiv", "Real", "Real", "Real", ..., numerator, denominator)
    limit = ("Filter.Tendsto", "Real", "Real", ("lam", "X", "Real", ratio),
             ("Filter.atTop", "Real", "Real.instPreorder"),
             ("nhds", "Real", ..., ("OfNat.ofNat", "Real", 1, ...)))
    match(declarations[MAIN]["type"], bind("forallE", assumptions, limit))


def unpack(src, dest):
    h = sha256()
    with lzma.open(src, "rb") as f, dest.open("xb") as out:
        for buf in iter(lambda: f.read(1 << 20), b""):
            require(out.tell() + len(buf) <= 3890092600, "size")
            h.update(buf)
            out.write(buf)
    require(h.hexdigest() == PROOF_SHA256, "proof SHA-256")


def index(data):
    names, decls, axioms = [""], {}, {}
    n = 0
    for m in re.finditer(rb'\n\{"(in|axiom|thm|def|opaque|quot|inductive)":.*', data):
        kind = m[1].decode()
        rec = json.loads(m[0])
        if kind == "in":
            node = rec.get("str") or rec["num"]
            prefix = names[node["pre"]]
            part = node["str"] if "str" in node else str(node["i"])
            names.append(prefix + "." + part if prefix else part)
            continue
        n += 1
        item = rec[kind]
        if kind in ("thm", "def", "opaque", "axiom"):
            name = names[item["name"]]
            if kind == "axiom":
                axioms[name] = item["type"]
            else:
                require(isinstance(item.get("value"), int), name)
            decls[name] = item
    require(n == 272457 and axioms == AXIOMS, "declarations")
    require(decls[MAIN]["type"] == 13929 and decls[MAIN]["value"] == 69019401, MAIN)
    formula(data[:961690], decls)
    return names, decls


EXPR = re.compile(rb'"ie":([0-9]+)[,}]')


def expression(data, i):
    lo, hi = 0, len(data)
    while lo < hi:
        mid = (lo + hi) // 2
        m = EXPR.search(data, mid)
        if m is None or int(m[1]) > i:
            hi = mid
        elif int(m[1]) < i:
            lo = m.end()
        else:
            a = data.rfind(b"\n", 0, m.start()) + 1
            b = data.find(b"\n", m.end())
            return json.loads(data[a:b])
    raise KeyError(i)


def references(data, names, root):
    todo, seen, used = [root], set(), set()
    edges = {"app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"),
             "letE": ("type", "value", "body"), "proj": ("struct",)}
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        e = expression(data, i)
        if "const" in e:
            used.add(names[e["const"]["name"]])
        if "proj" in e:
            used.add(names[e["proj"]["typeName"]])
        for tag, fields in edges.items():
            if tag in e:
                todo.extend(e[tag][field] for field in fields)
    return sorted(used)


RELEASE = "https://github.com/leanprover/lean4/releases/download/v4.35.0/"
CHECKERS = {
    "darwin": (2144664, 3346603, 897507697,
        "6505567d063fcc25e4df5830013fcb0ef06e2313df876054090e67e585ed0d0f",
        "a04a9864d071e0567e2a053ebf8c101101283d25eff3be3144d104bb4be56566"),
    "darwin_aarch64": (2080084, 2657240, 884857559,
        "54cc4959c68a6a7bb4a1798c57a077e66dfd33f1f63ca98e3fa1370763620b0e",
        "4dc91239adc01a07a8d974bad720d68a316ed21aef73847bb74a191696304e34"),
    "linux": (906911136, 4041833, 925899528,
        "fcba762b8ee976440bb826fc798617fe6d190ea9e40d26cf01e67552380d5de7",
        "23a32522ea2c79f4ec8b48916272b37a423bda171e57cd83cfcf142eec50e621"),
    "linux_aarch64": (921255229, 3989355, 928084075,
        "e41f3d83322afc77e2304181026e6eadc9667933ab8b0f019619144e46b0dd50",
        "1e65ffc8b0b3028741ed18750b6938d3a0eb11f67ae42aea4bcea85ecbb3bd8f"),
    "windows": (551269, 36669398, 902262322,
        "f3e680c819401c7466d609d69b6210349649eedc3f069eba842ae58996bf29af",
        "4b7ba57f7e4f50afb21374a4f8f980fe0c8d347fde91a1f70e0462749014baa0"),
}


def fetch_checker(folder):
    system = platform.system().lower()
    machine = platform.machine().lower()
    require(machine in ("x86_64", "amd64", "arm64", "aarch64"), "Use a local checker on this CPU")
    key = system + ("_aarch64" if machine in ("arm64", "aarch64") else "")
    require(key in CHECKERS, "Use a local checker on this platform")
    start, size, total, packed, plain = CHECKERS[key]
    end = start + size - 1
    url = RELEASE + "lean-4.35.0-" + key + ".zip"
    print(url, flush=True)
    req = Request(url, headers={"Range": f"bytes={start}-{end}", "Accept-Encoding": "identity"})
    with urlopen(req, timeout=120) as stream:
        require(stream.status == 206 and stream.getheader("Content-Range") ==
                f"bytes {start}-{end}/{total}", "Server did not return the requested interval")
        payload = stream.read(size + 1)
    require(len(payload) == size and sha256(payload).hexdigest() == packed, "Wrong release bytes")
    binary = zlib.decompress(payload, -15)
    require(sha256(binary).hexdigest() == plain, "Wrong checker digest")
    path = folder / ("con-leche.exe" if os.name == "nt" else "con-leche")
    with path.open("xb") as f:
        f.write(binary)
    path.chmod(0o700)
    return path


def main():
    parser = ArgumentParser()
    parser.add_argument("proof", nargs="?", type=Path, default=Path(__file__).with_name("proof.ndjson.xz"))
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--fetch", action="store_true", help="download pinned ConLeche")
    group.add_argument("--checker", type=Path, help="local con-leche executable")
    group.add_argument("--uses", metavar="THEOREM", help="direct proof references only")
    args = parser.parse_args()
    if not args.proof.is_file():
        parser.error(f"missing {args.proof}")
    exe = args.checker or shutil.which("con-leche")
    if not args.uses and not args.fetch and not exe:
        parser.error("use --fetch or --checker FILE")

    with TemporaryDirectory(prefix="qa-") as folder:
        work = Path(folder).absolute()
        proof = work / "proof.ndjson"
        unpack(args.proof, proof)
        with proof.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
            names, decls = index(data)
            if args.uses:
                if args.uses not in decls or "value" not in decls[args.uses]:
                    parser.error("no definition or theorem " + args.uses)
                print(*references(data, names, decls[args.uses]["value"]), sep="\n")
                return
        del names, decls
        checker = fetch_checker(work) if args.fetch else Path(exe).expanduser().absolute()
        cmd = [str(checker), "--verified", "--jobs=6", str(proof)]
        print(MAIN, *AXIOMS, sep="\n", flush=True)
        result = subprocess.run(cmd, cwd=work, check=True, stdout=subprocess.PIPE, text=True)
        require(result.stdout.strip() == "con-leche: accepted 272457 declarations (--verified)",
                "unexpected checker output")
        print(result.stdout.strip())


if __name__ == "__main__":
    main()
