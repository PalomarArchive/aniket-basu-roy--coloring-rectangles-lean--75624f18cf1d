# Coloring Rectangles

**Aniket Basu Roy**<br>
Department of Computer Science and Information Systems<br>
BITS Pilani, K K Birla Goa Campus

This Lean 4 project proves explicit linear bounds for fractional and ordinary coloring of rectangle intersection graphs. It accompanies Aniket Basu Roy, *Coloring Rectangles*, manuscript dated 24 December 2026. The formal statements can be read directly in [Challenge.lean](Challenge.lean). The proofs in [Solution.lean](Solution.lean) import the development in this repository.

## The two Comparator statements

Let $R_i=[\ell_i,r_i]\times[b_i,t_i]$ be a closed axis-parallel rectangle in $\mathbb R^2$ for each of $n$ indices. Assume $\ell_i\le r_i$ and $b_i\le t_i$. Distinct indices are adjacent when their rectangles share a point. Edge and corner contacts count. Segments, points and repeated rectangles are allowed.

Let $w$ be any natural upper bound on clique size and put $\gamma=3+2\sqrt 2$. One statement bounds the size of every pairwise intersecting subset. The other rules out an injectively indexed clique of size $w+1$. These hypotheses are equivalent since any larger finite clique contains $w+1$ distinct indices.

### Theorem 1 · Fractional coloring

[`ColoringRectanglesPaper.fractional`](Solution.lean) gives $d\le n(n+1)$ independent sets $S_j$ and nonnegative rational weights $q_j$ with

$$
\sum_{j:\,i\in S_j}q_j=1 \quad\text{for each }i,
\qquad
\sum_j q_j\le 6\gamma w=(18+12\sqrt 2)w.
$$

The list may repeat a set or assign weight zero. Taking $w=\omega(G)$ gives the corresponding upper bound on $\chi_f(G)$.

**Proof idea.** Each phase assigns rational rates until at least one unfinished rectangle reaches one unit of cumulative service. Fix a height meeting a rectangle served in the final phase. Clear denominators and label copies of the horizontal intervals at this height. Taking the connected components of each label on the ordered endpoint set gives a Grundy coloring, in which each block meets every earlier label. The First-Fit estimate bounds the duration by $\gamma w$. Tight horizontal slices for the positive rates give a neighborhood bound. Deleting and reinserting rectangles yields a fractional palette of cost six per unit of time. The finite construction of tight rates follows the manuscript appendix.

### Theorem 2 · Ordinary coloring

[`ColoringRectanglesPaper.ordinary`](Solution.lean) gives a proper coloring with palette size

$$
\left\lfloor\frac{59\,468\,570\,w}{5963}\right\rfloor.
$$

For $w>0$ this is strictly below $9973w$. Both statements include $n=0$. In particular the empty family admits an empty palette when $w=0$.

**Proof idea.** Assign dyadic intervals, control the cost of promotions by charging their supporters, and postpone some rectangles to later rounds. The geometric estimates and a finite calculation over 512 residue cases bound the palette size. The Lean proof uses an exact existential bisection. The algorithm in the manuscript allows slack in the split.

## Other results in the development

The following declarations are available in Lean. Only the two declarations above are selected in [comparator.json](comparator.json).

| Manuscript result | Entry point | Scope |
| --- | --- | --- |
| Lemma 7 | [`RectRound.duration_bound`](RectRound/Duration.lean) | Duration of a rational schedule under the coverage and load hypotheses |
| Theorem 1 | [`RectRound.theorem1_rational`](RectRound/Fractional.lean) and [`RectRound.theorem1_graph`](RectRound/GraphForm.lean) | Rational witnesses and graph inequality |
| Theorem 1, LP construction | [`RectRound.LP.verified_reduction` and `query_size`](RectRound/Queries.lean) | Checked solver replies, output and query bounds |
| Theorem 2 | [`ColoringRectangles.ordinaryColoring` and `fewerThan9973`](Ordinary/ColoringRectangles/Main.lean) | Ordinary coloring and strict estimate for positive clique bound |
| Theorem 3 and Corollary 4 | [`RectRound.theorem3_exists` and `corollary4_exists`](RectRound/Fractional.lean) | Numerical existence bounds |
| Corollary 5 | [`RectRound.corollary5_exists`](RectRound/Results.lean) | Numerical existence bound with explicit constants |

**The LP guarantee is different.** Write $K=8\gamma$. For rational endpoints the reduction targets cost at most $Kw$. It checks proposed rational rates and their common denominator. Suitable replies guarantee success. It makes at most $n$ requests with $n$ variables and at most $2n^2+4n$ rows each. See [Queries.lean](RectRound/Queries.lean) for the precise guarantees on successful runs and the solver contract.

**Rounding.** For $n\ge1$, $2<\rho<K$ and $\varepsilon>0$, the numerical bound of Theorem 3 is

$$
\chi(G)\le \bigl[\rho(1+\ln(K/\rho))+\varepsilon\bigr]\chi_f(G)
   + B_{\rho,\varepsilon}\ln(2n).
$$

The constant is uniform in the family. Corollary 4 gives coefficient $2+2\ln(4\gamma)+\varepsilon$ with an additive $B_\varepsilon\ln(2n)$. Corollary 5 gives $\chi(G)<55\chi_f(G)+960\ln n$.

The algorithmic reductions take explicit weighted packing guarantees as hypotheses. See [GraphForm.lean](RectRound/GraphForm.lean) and [EndToEnd.lean](RectRound/EndToEnd.lean). The numerical existence bounds do not require an efficient oracle. General LP and weighted packing solvers, an executable version of the ordinary coloring algorithm, and the manuscript's polynomial running times lie outside the verified scope.

## Reproduce the checks

Use Linux with Git, Bash, Python 3, Ruby, [elan](https://github.com/leanprover/elan) and bubblewrap (`bwrap`) with sandboxing available. The root [lean-toolchain](lean-toolchain) selects Lean 4.37.1. The root [Lake manifest](lake-manifest.json) fixes the dependencies, including Mathlib. Run the following commands from the repository root with network access for the first dependency and cache downloads.

```bash
lean --version
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
bash scripts/verify-comparator.sh
```

The last command fetches the cache and invokes the toolchain's sandboxed Comparator with Lean, con-ron and NanoDa. It adds the two external kernel paths to a temporary configuration. Keep the committed `comparator.json` unchanged. Check for acceptance by all three kernels and the final message `Your solution is okay!`

[Challenge.lean](Challenge.lean) deliberately ends the two target statements with `sorry`. [Solution.lean](Solution.lean) supplies independent proofs of the same statements without importing Challenge. The proof development has no `sorry`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For the wider build, smoke tests, axiom reports and independent Python calculation, run these additional commands from the same root.

```bash
bash verify.sh
bash Ordinary/verify.sh
```

[Audit.lean](Audit.lean) lists 95 declarations. The standalone [ordinary audit](Ordinary/Audit.lean) lists 87. These lists overlap in scope and are separate from the two Comparator targets. The Python comparison provides a cross-check of the 512 values. The Lean proof carries its own finite verification.

**Evidence.** The author's local sandboxed run reported acceptance by all three kernels for the solution with both targets selected. This is a local verification report. No Palomar registration or independent assessment of the correspondence to the paper is claimed.

## Mathematical sources and version history

Gajjala, Khan, Raman and Ray already proved a linear ordinary coloring bound. This project studies explicit coefficients, rational witnesses and the proofs behind these estimates. The novelty of the individual improvements has not been independently established. The following preprints are particularly relevant.

- Shira Zerbib, [A linear bound for piercing axis-parallel rectangles](https://hexagonmath.org/2612.01301v2), Lemmas 6 and 7, for labels and marks.
- Rishikesh Gajjala, Arindam Khan, Rajiv Raman and Saurabh Ray, [weighted rectangle packing and linear coloring](https://hexagonmath.org/2612.01383v2), Theorems 1 and 2 and Sections 4–6, for the packing guarantee, dyadic assignment and postponement.
- Sajad Faghfoor Maghrebi, [First-Fit on interval graphs](https://arxiv.org/abs/2612.35875v1), Theorem 1.1 and Sections 4–5, for the interval estimate. The related [interval formalization](https://github.com/sfmqrb/lean-verifications-firstfit-intervals) is not imported here.

The dated manuscript is identified by a PDF checksum in the metadata. It is not bundled here. The manuscript describes version 4 of the companion on Lean 4.19.0. This repository contains the Lean 4.37.1 port with explicit Comparator statements. [formalization.yaml](formalization.yaml) records the source versions and theorem correspondence. For reproducibility, cite the paper and include the repository URL and full Git commit of the version used.

## Authorship, tools and licence

Aniket Basu Roy is the author and responsible maintainer. OpenAI ChatGPT and Codex provided extensive assistance with mathematical arguments, literature research, manuscript drafting, Lean code and tests. The [AI-assistance disclosure](AI-ASSISTANCE.md) describes the work and its review status.

This repository is distributed under the [Apache License 2.0](LICENSE). The three scripts in [scripts/](scripts/) come from [PalomarTemplate at commit 40509cb5](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6). The Lake manifest adapts the template's dependency pins to this package. Separately fetched dependencies retain their own licences.
