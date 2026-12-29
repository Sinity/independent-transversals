"""Standalone replay of the eight-row identity. Python 3 and a GNU C++20 compiler."""
from pathlib import Path
import gzip
import json
import subprocess
import tempfile
import hashlib
import sys

def require(test):
    if not test:
        raise ValueError("invalid certificate")

def feed(path):
    data = path.read_bytes()
    print("SHA256", hashlib.sha256(data).hexdigest(), flush=True)
    obj = json.loads(gzip.decompress(data))
    require((obj["rows"], obj["degree"], obj["edge_limit"]) == (8, 3, 28))
    d = obj["denominator"]
    require(type(d) is int and 0 < d < 2**68 and d % 128 == 0)
    require(len(obj["slack"]) + len(obj["row"]) < 2**19)
    yield f"{d} {len(obj['slack'])} {len(obj['row'])}\n"
    for code, marks, v in obj["slack"]:
        require(type(v) is int and 0 < v < 2**68)
        require(type(marks) is list and 1 <= len(marks) <= 3)
        n = 8 - len(marks)
        require(all(type(i) is int and 0 <= i < n for i in marks))
        require(sorted(marks) == marks)
        require(len(code) == n*(n-1)//2 and set(code) <= set("012"))
        yield f"{code} {''.join(map(str, marks))} {v}\n"
    for code, j, v in obj["row"]:
        require(type(v) is int and abs(v) < 2**68)
        require(type(j) is int and 0 <= j < 7)
        require(len(code) == 21 and set(code) <= set("012"))
        yield f"{code} {j} {v}\n"

if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    path = Path(sys.argv[1]) if len(sys.argv)>1 else here/"eight.json.gz"
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"verify"
        subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-ftrapv",
                        str(here/"verify.cpp"), "-o", str(exe)], check=True)
        subprocess.run([str(exe)], input="".join(feed(path)), text=True, check=True)
