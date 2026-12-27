#!/usr/bin/env python3
"""Unpack the data modules of the certificates and compare all Lean modules with the manifest.

    python3 unpack.py              unpack the data, then check all modules
    python3 unpack.py --check      only check the modules
    python3 unpack.py --clean      remove the unpacked modules again

The data modules are stored in the files of Certificates. Lean needs them as .lean files in LeanCode/N31, and this program
writes these files. Certificates/MANIFEST.sha256 holds the SHA-256 of every module below LeanCode, of a data module in
its unpacked form, in the format of sha256sum. A module is written only if its SHA-256 is that of the manifest.
The program needs Python 3 with its standard library, and a C compiler for the programs in Certificates/programs.
"""
import argparse
import glob
import hashlib
import os
import sys
import tarfile
import tempfile
from concurrent.futures import ProcessPoolExecutor

ROOT = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(ROOT, "Certificates")
sys.path.insert(0, os.path.join(DATA, "programs"))
import native
import searchdata
import treedata

KINDS = (".units", ".trees", ".tar.xz")
LAST = "the last theorems of the search"     # these modules are written from the tables in Certificates/programs
FOLDER = "LeanCode/N31/"
# The modules of LeanCode/N31 that are stored as they are; all others of this folder are data.
READABLE = """Base CBase Cases ColFin ColFinT Exc Exc3 Final Left Left8 Loc LocK Main Maps Marks More NearR None Proof Ref
    RefA RefB RefC RefData SlimCut SlimK SlimPK SlimPcut StarPrices Statement""".split()


def manifest():
    entries = {}
    with open(os.path.join(DATA, "MANIFEST.sha256"), encoding="utf-8") as f:
        for line in f:
            digest, name = line.rstrip("\n").split("  ", 1)
            entries[name] = digest
    return entries


def digest_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def missing():
    """The files of the release of this repository that are not in Certificates, or not complete."""
    errors, name = [], os.path.join(DATA, "RELEASE.sha256")
    if os.path.exists(name):
        with open(name, encoding="utf-8") as f:
            files = [line.rstrip("\n").split("  ", 1) for line in f]
        for digest, file in files:
            path = os.path.join(DATA, file)
            if not os.path.exists(path):
                errors.append("missing: Certificates/%s, a file of the release (see Certificates/README.md)" % file)
            elif digest_of(path) != digest:
                errors.append("differs from RELEASE.sha256: Certificates/%s" % file)
    return errors


def modules(file):
    """The modules of one file of Certificates: name and text."""
    if file.endswith(".tar.xz"):
        with tarfile.open(file, "r:xz") as tar:
            for member in tar:
                if member.isfile():
                    yield member.name, tar.extractfile(member).read()
    elif file == LAST:
        for name, text in searchdata.last_theorems().items():
            yield "L/" + name, text.encode()
    else:
        program = treedata if file.endswith(".trees") else searchdata
        with open(file, "rb") as f:
            data = f.read()
        for name, text in program.unpack(data, os.path.join(DATA, "programs")).items():
            yield name, text.encode() if isinstance(text, str) else text


def unpack(file):
    """Write the modules of one file."""
    entries, bad, count = manifest(), [], 0
    for name, data in modules(file):
        digest = entries.get(FOLDER + name)
        if digest is None:
            bad.append("%s: %s is not in the manifest" % (file, name))
            continue
        if hashlib.sha256(data).hexdigest() != digest:
            bad.append("%s: %s differs from the manifest" % (file, name))
            continue
        path = os.path.join(ROOT, *(FOLDER + name).split("/"))
        os.makedirs(os.path.dirname(path), exist_ok=True)
        part = path[:-len("lean")] + "%d.lean.part" % os.getpid()     # a module can be in several files, written side by side
        with open(part, "wb") as f:
            f.write(data)
        os.replace(part, path)
        count += 1
    return count, bad


def check(job):
    name, digest = job
    path = os.path.join(ROOT, *name.split("/"))
    if not os.path.exists(path):
        return "missing: " + name
    if digest_of(path) != digest:
        return "differs from the manifest: " + name
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true", help="only compare the modules with the manifest")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked modules")
    parser.add_argument("--jobs", type=int, default=os.cpu_count(), help="number of processes; each needs up to 3 GB of memory")
    args = parser.parse_args()
    entries = manifest()
    if args.clean:
        count = 0
        for name in entries:
            path = os.path.join(ROOT, *name.split("/"))
            if name.startswith(FOLDER) and name[len(FOLDER):-len(".lean")] not in READABLE and os.path.exists(path):
                os.remove(path)
                count += 1
        print("%d modules removed." % count)
        return
    errors = [] if args.check else missing()
    if errors:
        sys.exit("\n".join(errors[:20]))
    with tempfile.TemporaryDirectory() as folder:
        if not args.check:
            native.build(folder)
        with ProcessPoolExecutor(args.jobs) as pool:
            if not args.check:
                files = [f for kind in KINDS for f in sorted(glob.glob(os.path.join(DATA, "*" + kind)), key=lambda f: -os.path.getsize(f))] + [LAST]
                total = 0
                for file, (count, bad) in zip(files, pool.map(unpack, files)):
                    total += count
                    errors += bad
                    print("%s: %d modules" % (file if file == LAST else os.path.relpath(file, ROOT), count), flush=True)
                print("%d modules written from %d files." % (total, len(files) - 1))
            errors += [e for e in pool.map(check, sorted(entries.items()), chunksize=16) if e]
    if not errors:
        print("All %d modules agree with the manifest." % len(entries))
    for e in errors[:20]:
        print(e, file=sys.stderr)
    if errors:
        sys.exit("%d errors." % len(errors))


if __name__ == "__main__":
    main()
