# A sharp planar lower bound for exact min-max two-box covering

Köksal Berkay Denktaş · [ORCID](https://orcid.org/0009-0008-9261-1007)

Given a finite set of points, cover every point with two axis-aligned boxes and minimize the larger individual volume. This paper proves an $\Omega(N\log N)$ worst-case lower bound for exact decision in a deterministic algebraic computation tree, for every fixed dimension $d\ge2$ and each elementary symmetric side-length score $e_j$ with $2\le j\le d$. For planar area this matches the known $O(N\log N)$ algorithm and gives exact optimization complexity $\Theta(N\log N)$.

The reduction forces two opposite anchored rectangles, encodes gaps as forbidden ranges of widths, and keeps the input points distinct even when the original real coordinates repeat. A product-grid construction extends the lower bound to volume, surface area, and the other stated scores in higher dimensions.

[Read the paper (PDF)](paper/Denktas%20-%20A%20sharp%20planar%20lower%20bound%20for%20exact%20min-max%20two-box%20covering.pdf) · [LaTeX source](paper/paper.tex)

## Reproduce the checks

Use Lean 4.36.0 and Python 3.8 or later. No mathlib dependency is needed.

```sh
./check.sh
```

Set `LEAN=/path/to/lean` to use a particular Lean executable.

[TwoBox.lean](TwoBox.lean) proves four order-theoretic results under explicit hypotheses on finite interval families, overlap, and gap conditions. See [AXIOMS.txt](AXIOMS.txt) for the axiom report. The general coordinate construction, grid lift and computation-tree lower bound are supplied in the manuscript.

[check.py](check.py) performs 4,800 exact rational planar feasibility checks on 800 input vectors, including repeated inputs and gap equalities. It also compares 64 three-dimensional grid lifts with the corresponding planar instances.

## Build the PDF

The release PDF was compiled with pdfTeX 1.40.29 from TeX Live 2026 with AMS-LaTeX, Latin Modern, and hyperref.

```sh
cd paper
export SOURCE_DATE_EPOCH=1797638400 FORCE_SOURCE_DATE=1
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```

## Citation and license

The manuscript citation is in [CITATION.cff](CITATION.cff). The paper and companion materials are licensed under [CC BY 4.0](LICENSE).
