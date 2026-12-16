# Source integration pending

The exact inputs required by the checklist are the original pasted TeX with the title *Nonstarred Extremal Families in Erdős Problem #272: Eventual Exactness, Stability and Pair-Shadow Bounds*, the section-body erdos272_addendum.tex, and the user's integrate_erdos272.py. They were unavailable in the supplied attachments and checked local locations. The original and addendum PDF renderings are preserved under SNAPSHOTS. No original.tex was fabricated and the unrelated main 2.tex was excluded.

When the matching sources are available:

1. Save the original byte-for-byte as original.tex, then verify the title and labels lem:supply, lem:budget, lem:hit, thm:near, thm:main, sec:root, sec:audit, and sec:checks. Save the original, addendum and integrator hashes before any edits.
2. Run `python3 integrate_erdos272.py original.tex --output manuscript_with_addendum.tex --pdf` in a separate working copy. Alternatively insert the addendum section body immediately before `\section{Scope and remaining questions}\label{sec:audit}`. Use the single abstract sentence in PATCH.tex, preserve existing labels and author metadata, and cross-reference existing prerequisites instead of redefining them. Do not splice the stand-alone front matter into the manuscript.
3. Apply the paragraph-level replacements in PATCH.tex to the working copy, preserving the candidate label and the AI disclosure. The broader written bookkeeping is in the [prior audit insertions](../Audit/REPAIRS.tex) and the current report. Retain the original and unpatched merged source as separate snapshots. The explicit ambient-admissibility sentence changes no intended theorem. The original near-star statement already embraces the near-full-core special case.
4. Compile with `latexmk -pdf -interaction=nonstopmode -halt-on-error manuscript_with_addendum.tex`. Compare theorem references and scan the build log for missing or duplicate labels, undefined references, and overfull boxes. Only the proposed-edits preview was compiled for this audit; an integrated build log still requires the matching source.

The bibliography correction traces to the active PDF hyperlink for [Wu's repository](https://github.com/killtoki123456/Erdos-Problem-272-An-Independent-Proof-with-an-Explicit-Threshold). No external proof claim was promoted.
