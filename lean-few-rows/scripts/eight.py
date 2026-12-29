"""Generate scratch tables for the eight-row checker. Python 3 and GNU C++20.

    python3 -IB scripts/eight.py path/to/eight.json.gz path/to/verify.cpp OUT --compare

No cached basis. OUT must be new. Only the pinned reader's graph and Label
code is used by the generator. --compare also runs its full arithmetic,
instrumented to dump the residual keyed by Label.best.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

VERIFIER = 'fd4aa8460ce92e9c5158e4eedb3851491f2aec09dcbdffe0b4b4e66ffca2a43c'


def require(ok):
    if not ok:
        raise ValueError('bad input, version or arithmetic mismatch')


def feed(path, staged, dest):
    """Same text interface as check.py, or signed groups from the sparse search."""
    data = path.read_bytes()
    print('input', hashlib.sha256(data).hexdigest(), flush=True)
    if data.startswith(b'\x1f\x8b'):
        data = gzip.decompress(data)
    if staged:
        dest.write_text(data.decode('ascii'))
        return
    obj = json.loads(data)
    require((obj['rows'], obj['degree'], obj['edge_limit']) == (8, 3, 28))
    d = obj['denominator']
    a, b = obj['slack'], obj['row']
    require(type(d) is int and 0 < d < 2**68 and d % 128 == 0 and len(a) + len(b) < 2**19)
    with dest.open('w') as f:
        print(d, len(a), len(b), file=f)
        for code, marks, value in a:
            require(type(value) is int and 0 < value < 2**68)
            require(type(marks) is list and 1 <= len(marks) <= 3 and sorted(marks) == marks)
            k = 8 - len(marks)
            require(all(type(i) is int and 0 <= i < k for i in marks))
            require(len(code) == k * (k - 1) // 2 and set(code) <= set('012'))
            print(code, ''.join(map(str, marks)), value, file=f)
        for code, j, value in b:
            require(type(value) is int and abs(value) < 2**68)
            require(type(j) is int and 0 <= j < 7 and len(code) == 21 and set(code) <= set('012'))
            print(code, j, value, file=f)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('verifier', type=Path)
    parser.add_argument('out', type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--compare', action='store_true')
    mode.add_argument('--staged', action='store_true')
    args = parser.parse_args()
    src = args.verifier.read_bytes()
    require(hashlib.sha256(src).hexdigest() == VERIFIER)
    out = args.out.resolve()
    out.mkdir(parents=True)
    feed(args.input, args.staged, out / 'input')
    text = src.decode('ascii')
    (out / 'label.hpp').write_text(text[:text.index('using Pair=')])

    def build_run(file, name, *opts):
        start = time.monotonic()
        subprocess.run(['g++', '-std=c++20', '-O3', '-march=native', '-ftrapv', '-I.',
                        str(file), '-o', name], cwd=out, check=True)
        with (out / 'input').open() as f:
            subprocess.run(['./' + name, *opts], cwd=out, stdin=f, check=True)
        print(name, 'including compilation %.2fs' % (time.monotonic() - start), flush=True)

    build_run(Path(__file__).resolve().with_suffix('.cpp'), 'generate',
              *(['staged'] if args.staged else []))
    if args.compare:
        # Keep the original assertion checks. Only append output.
        tail = text.rindex('}')
        (out / 'reference.cpp').write_text('#include <fstream>\n#include <map>\n' + text[:tail] + r"""
    ofstream out("reference.txt");
    for(auto [u,v] : map<Key,Z>(residual.begin(), residual.end()))
        out << u << " " << decimal(v) << "\n";
    out.close(); assert(out);
}
""")
        build_run('reference.cpp', 'reference')
        expected = (out / 'reference.txt').read_bytes()
        require(expected == (out / 'actual.txt').read_bytes())
        print('identical class-by-class', expected.count(b'\n'), hashlib.sha256(expected).hexdigest())


if __name__ == '__main__':
    if not __debug__:
        sys.exit('run with assertions enabled')
    main()
