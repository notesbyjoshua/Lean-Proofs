# Rank-pattern capacity certificates

The nine files correspond in order to the entries of `rankCatalogue` in [RankPatterns.lean](../RankPatterns.lean). The generator searches for independent classes in a graph whose vertices are masks compatible with the specified AP members. A root either certifies this entire pool or uses nonstarredness to branch over all pool members avoiding a specified point. A tree can also split into families that contain a given mask and families that omit it.

The packed stream uses three Base64 characters per integer, most significant digit first. A root tag of 0 is followed by a tree. A root tag of 1 is followed by a point, a branch count, and a mask and tree for each branch. A tree tag of 0 is followed by a class count and length-prefixed classes. A tree tag of 1 is followed by the split mask and its two subtrees. [The Lean parser and verifier](../PackedRankCapacity.lean) reads the entire stream and checks the candidate pools and bounds.

To regenerate one file, run from `Erdos 272/N15`. The example selects index 5, the footprint of the 49-member family.

```sh
rank_tmp=$(mktemp -d)
g++-15 -O3 -std=c++17 rank-capacity/generate.cpp -o "$rank_tmp/generate"
python3 -c 'from pathlib import Path; import re; s=Path("RankPatterns.lean").read_text().split("def rankCatalogue",1)[1]; print("\n".join(x.replace(",","") for x in re.findall(r"\[([0-9, ]+)\]",s)))' \
  > "$rank_tmp/patterns.txt"
"$rank_tmp/generate" "$rank_tmp/patterns.txt" "$rank_tmp/case.packed" 5
tr -d '\n' < "$rank_tmp/case.packed" > "$rank_tmp/05.txt"
```

Generation may choose different colorings on another platform. The Lean checks use the supplied colors and its own compatibility relation.
