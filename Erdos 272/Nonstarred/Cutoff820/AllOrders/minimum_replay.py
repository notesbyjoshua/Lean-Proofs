"""Recheck the direct range using the minimum row and the span correction.

The archived reference program is unchanged. Reuse its stock, low-count
and price functions. This is an arithmetic regression, not a Lean proof.
"""
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

REFERENCE = Path(__file__).resolve().parent / "all820"


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Archived input changed near {old!r}")
    return text.replace(old, new)


def program():
    original = (REFERENCE / "direct.cpp").read_text()
    first = original.index(" for(int g=2;g<=998;g++){")
    last = original.index("I nonunit", first)
    text = original[:first] + """
 for(int g=2;g<=998;g++) for(int b=2;b<=g;b++) if(g%b==0){
   I rho=find(pf[g].begin(),pf[g].end(),pf[b][0])-pf[g].begin();
   for(I q=2;q<=7;q++){
     I cost=q*rho;
     for(int p:pf[b]) if(p!=pf[g][0])
       cost+=min(2*q,(I)(998-g)*(b/p)/g);
     H[q][g]+=max(0LL,cost-phi[b]);
   }
 }
}
""" + original[last:]
    text = replace_once(text, "for(I r=4;r<=top;r++){",
                        "for(I r=4;r<=top;r++)for(I early=0;early<=1;early++){")
    text = replace_once(text, "for(I s=r;s<=top;s++){",
                        "if(!early){gp=nonunit(n,r);P=S(n,r);} for(I s=r;s<=top;s++){")
    text = replace_once(text, "for(I i=0;i<r;i++)", "for(I i=0;i<r-early;i++)")
    text = replace_once(text, "tri(s-1):n", "tri(s-1):(early?n-2:0)")
    text = replace_once(text, "):tri(r-2)", "):(early?tri(r-2):0)")
    return replace_once(text, "for(I a=820;a<1000;a+=5)recur(a,a+4);",
                        "for(I a=820;a<1000;a++)if(!tiny(a,a))return 1;")


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Enable Python assertions for the price generator")
    fees = subprocess.check_output([sys.executable, "-B", "gen7.py"], cwd=REFERENCE)
    with TemporaryDirectory() as tmp:
        source = Path(tmp) / "minimum.cpp"
        exe = Path(tmp) / "minimum"
        source.write_text(program())
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3",
                        "-fsanitize=undefined", "-fno-sanitize-recover=all",
                        str(source), "-o", str(exe)], check=True)
        out = subprocess.check_output([exe], input=fees)
    rows = [tuple(map(int, line.split())) for line in out.splitlines()]
    if [(lo, hi) for lo, hi, count in rows if count > 0] != [(n, n) for n in range(820, 1000)]:
        raise ValueError("Incomplete single-order coverage")
    total = sum(count for _, _, count in rows)
    if total != 501529:
        raise ValueError(f"Interval count changed to {total}")
    print(f"Minimum-row comparison passed for {len(rows)} orders, {total} intervals")


if __name__ == "__main__":
    main()
