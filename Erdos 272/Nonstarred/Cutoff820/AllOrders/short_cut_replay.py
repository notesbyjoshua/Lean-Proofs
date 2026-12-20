"""Arithmetic experiment with the one-boundary cut estimate.

Run from AllOrders. The archived sources stay unchanged. Lean proves the
price bounds independently. This script checks the proposed numerical
comparison and the coverage of the order groups, outside the kernel.
"""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from minimum_replay import REFERENCE, program, replace_once


def bridge():
    text = (REFERENCE / "bridge.cpp").read_text()
    text = replace_once(text, "for(I r=4;r<=s;r++){",
                        "for(I r=7;r<=s;r++)for(I early=0;early<=1;early++){")
    text = replace_once(text, " I gp=min(nonunit(n,4),nonunit(n,r)+r*(r-1)*(r-2)/6);",
                        """ I ma=0;
 if(early)for(I g=1;g<n;g++){
 I y=0;for(I t=1;t<=r-2;t++)if(g%t==0)y+=tri(r-t-1)-(t==1);
 ma=max(ma,y);}
 I gp=min(nonunit(n,4),nonunit(n,r)+ma);
 P=min(S(n,4),S(n,r)+(early?tri(r-2):0));""")
    for before, after in [
        ("i<r;i++", "i<r-early;i++"),
        ("a+n*(j-1)", "a+early*(n-2)*(j-1)"),
        ("n+(T+ex)", "early*(n-2)+(T+ex)"),
        ("p-P+S(n,r)", "p-(early?tri(r-2):0)"),
    ]:
        text = replace_once(text, before, after)
    return text


def comparison(direct):
    text = replace_once(program(), "r=4;r<=", "r=7;r<=") if direct else bridge()
    # A single short row is covered by the +1 in the target.
    text = replace_once(text, "goal=tri(lo-1)-1", "goal=tri(lo-1)")
    first = text.index(" I bp=")
    last = text.index(" X=min(X,z0);", first)
    return text[:first] + """ I Q=pl-w*(n-rp);
 I j=Q<=0?0:(root(8*Q-1)-1)/2;
 assert(Q<=0||(tri(j+1)>=Q&&tri(j)<Q));
 z0=Q<=0?n:z0+max(0LL,n-rp-w-j);}
""" + text[last:]


def prices():
    rows = subprocess.check_output([sys.executable, "-B", "gen7.py"], cwd=REFERENCE)
    rows = [list(map(int, line.split())) for line in rows.splitlines()]
    # Compare the numerical inputs with all the proposed Lean constants.
    text = Path(__file__).with_name("FiniteData.lean").read_text()
    tree = text.split("def packed ", 1)[1].split("def value ", 1)[0]
    leaves = [int(x) for x in re.findall(r"\b\d{12,}\b", tree)]
    if len(rows) != 156 or any(len(row) != 7 for row in rows):
        raise ValueError("Wrong table shape")
    if leaves != [sum(v << (16*i) for i, v in enumerate(row)) for row in rows]:
        raise ValueError("The proposed price rows differ")
    return rows


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Enable assertions")
    rows = prices()
    for name, start, stop, width in [("direct", 820, 1000, 7), ("bridge", 1000, 14400, 5)]:
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / name
            src = exe.with_suffix(".cpp")
            src.write_text(comparison(name == "direct"))
            subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3",
                            "-fsanitize=undefined", "-fno-sanitize-recover=all",
                            str(src), "-o", str(exe)], check=True)
            values = "".join(" ".join(map(str, row[:width])) + "\n" for row in rows)
            out = subprocess.check_output([exe], input=values, text=True)
        cursor, total = start, 0
        for line in out.splitlines():
            lo, hi, count = map(int, line.split())
            if lo != cursor or hi < lo or hi >= stop or count <= 0:
                raise ValueError(line)
            cursor = hi+1
            total += count
        if cursor != stop:
            raise ValueError(f"Missing orders from {cursor}")
        print(f"{name} passed {len(out.splitlines())} groups and {total} intervals")


if __name__ == "__main__":
    main()
