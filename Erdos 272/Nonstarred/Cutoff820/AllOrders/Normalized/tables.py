"""Extract candidate rows for the integer verifier, without modifying the archive.

The numbers are untrusted. In particular the contact costs and selected low
bounds are still mathematical obligations even after the scalar check passes.
Run from AllOrders. The output is one JSON object per interval.
"""
from pathlib import Path
import json
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "Fiber"
BASE = HERE.parent / "all820"


def extract():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    fees = subprocess.check_output([sys.executable, "-B", "gen7.py"], cwd=BASE, env=env)
    code = (ARCHIVE / "audit.inc").read_text()
    site = "  for(I t=l;t<=n;t++){\n   I left="
    if code.count(site) != 1:
        raise RuntimeError("Unexpected scalar loop")
    # cap already contains suffix minima. Recover individual selected bounds
    # so that the mathematical justification requires only the selected levels.
    code = code.replace("I cap[2][8]={};", "I cap[2][8]={},chosen[2][8]={};")
    code = code.replace("bound=min(bound,L(n,m,i,forced,l,df));",
                        "chosen[a][i]=L(n,m,i,forced,l,df);bound=min(bound,chosen[a][i]);")
    code = code.replace(site, """  for(I j=1;j<=7;j++)cout<<raw[j]<<" ";
  for(I a=0;a<=1;a++)for(I j=1;j<=6;j++)cout<<chosen[a][j]<<" ";
  cout<<endl;
""" + site)
    with TemporaryDirectory() as work:
        tmp = Path(work)
        (tmp / "audit.inc").write_text(code)
        (tmp / "core.inc").write_bytes((ARCHIVE / "core.inc").read_bytes())
        for name in ("direct", "wide"):
            (tmp / "check.cpp").write_bytes((ARCHIVE / (name + ".cpp")).read_bytes())
            subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O2",
                            "-fsanitize=undefined", "-fno-sanitize-recover=all",
                            "check.cpp", "-o", "check"], cwd=tmp, check=True)
            tree = ARCHIVE / (name + ".tree")
            raw = subprocess.check_output([str(tmp / "check"), str(tree)], cwd=tmp, input=fees)
            rows = iter(raw.decode().splitlines())
            for line in tree.read_text().splitlines():
                tag, *fields = line.split()
                if tag == "B":
                    box = list(map(int, fields))
                if tag == "I":
                    values = list(map(int, next(rows).split()))
                    if len(values) != 19:
                        raise ValueError(line)
                    yield dict(box=box, interval=list(map(int, fields)), weights=values[:7],
                               common=values[7:13], rooted=values[13:])
            summary, = rows
            print(summary, file=sys.stderr)


if __name__ == "__main__":
    for row in extract():
        print(json.dumps(row, separators=(",", ":")))
