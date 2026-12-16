"""Recover Appendix A's displayed Python from the pinned manuscript rendering."""
from pathlib import Path
import re
import pymupdf

root = Path(__file__).resolve().parents[1]
doc = pymupdf.open(root / 'SNAPSHOTS/original-rendering.pdf')
assert len(doc) == 32
pages = [page.get_text(sort=True) for page in doc]
text = '\n'.join(pages[29:32])
assert 'Exact finite arithmetic and endpoint comparisons' in text
text = text[text.index('from fractions import Fraction as F'):text.index('\nReferences')]
lines = []
for line in text.splitlines():
    if 'Nonstarred extremal bounds' in line or re.fullmatch(r'\s*(30|31|32)\s*', line):
        continue
    m = re.fullmatch(r'( *)(.*)', line)
    assert m
    # The rendered verbatim block anchors its first column at the left margin.
    # PDF layout inserts alignment spaces; only indentation and quotes are normalized.
    indent, source = len(m[1]), re.sub(r' {2,}', ' ', m[2].strip())
    if source:
        lines.append((' ' * indent) + source.replace('’', "'").replace('‘', "'"))
print('\n'.join(lines))
