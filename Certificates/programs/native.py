"""The C programs of this folder, compiled once for all processes.

    build(folder)    compile bounds.c, rows.c and zpack.c as a shared library and units.c with zpack.c as a program,
                     and write the uncompressed tables search<N>.case and *.txt into the folder
    library()        the shared library, for ctypes
    path(name)       a file of the folder: the program "units", "search<N>.case" or a table

unpack.py calls build; the processes that it starts find the folder by the variable TAMMES_PROGRAMS.
"""
import ctypes
import glob
import lzma
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def compiled(compiler, options, names, target):
    extra = ["-DNOLIBC"] if "leanc" in compiler else []
    subprocess.run([compiler, "-O3", "-w", *extra, *options, "-o", target, *(os.path.join(HERE, name) for name in names)],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def build(folder):
    for compiler in filter(None, (os.environ.get("CC"), "cc", "gcc", "clang", "leanc")):
        try:
            compiled(compiler, ["-shared", "-fPIC"], ["bounds.c", "rows.c", "zpack.c"], os.path.join(folder, "bounds.so"))
            compiled(compiler, [], ["units.c", "zpack.c"], os.path.join(folder, "units"))
            break
        except (OSError, subprocess.CalledProcessError):
            continue
    else:
        sys.exit("unpack.py: a C compiler is needed (cc, gcc or clang); its name can be given in the variable CC")
    for name in glob.glob(os.path.join(HERE, "*.case.xz")) + glob.glob(os.path.join(HERE, "*.txt.xz")):
        with lzma.open(name) as f, open(os.path.join(folder, os.path.basename(name)[:-3]), "wb") as g:
            g.write(f.read())
    os.environ["TAMMES_PROGRAMS"] = folder


def path(name):
    return os.path.join(os.environ["TAMMES_PROGRAMS"], name)


def library():
    if not hasattr(library, "lib"):
        library.lib = ctypes.CDLL(path("bounds.so"))
        library.lib.statesize.restype = ctypes.c_longlong
    return library.lib
