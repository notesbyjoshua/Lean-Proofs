"""Produce explicit integer cuts and test choices. Lean verifies all of them."""
from reference_boxes import visit, table, N, F
from pathlib import Path

Q = 200*2**45
prices = {z:(t,k) for z,t,k in table}

def emit(tokens, box):
    tag = next(tokens)
    if tag == "F":
        return ".f"
    if tag.startswith("S"):
        z = int(tag[1:])
        t,k = prices[z]
        return f"(.s {z} {t} {k})"
    d = "LRP".index(tag)
    axis = ["len","left","pivot"][d]
    u,v = box[d]
    m = (u+v)/2
    assert (m*Q).denominator == 1
    a,b = [emit(tokens, box[:d]+[p]+box[d+1:]) for p in [(u,m),(m,v)]]
    return f"(.{axis} {int(m*Q)}\n{a} {b})"

def generate():
    root = [(F(17*N,200),F(7*N,25)),(F(0),F(N)),(F(0),F(N))]
    yield 'import Nonstarred.Cutoff820.AllOrders.Grid\n\nnamespace Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid\nset_option maxRecDepth 10000\nset_option maxHeartbeats 40000000\n'
    for odd in [True,False]:
        tree = []
        visit(root,odd,tree)
        tokens = iter(tree)
        name = str(odd).lower()
        yield f'def tree_{name} : Tree :=\n{emit(tokens,root)}\n'
        assert next(tokens,None) is None
        yield f'theorem pass_{name} : check {name} tree_{name} initial = true := by decide +kernel\n#print axioms pass_{name}\n'
    yield 'end Erdos272.Nonstarred.Cutoff820.AllOrders.Reference.Grid\n'

if __name__ == "__main__":
    Path(__file__).with_name('GridData.lean').write_text('\n'.join(generate()))
