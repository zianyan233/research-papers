# Zero-defect finite-trace obstruction at widths $(4,9,9,8)$

**Status: partial research result.** This is a companion to the [one-defect trace note](NOTE.md), motivated by the ordinary Daniely–Shwartz branch of Hanneke, Moran and Waknine's [COLT 2024 Open Question 6](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf#page=4).

## Exact scope

Consider the ordinary eight-coordinate product pseudocube in the finite coloured-trace model with two disjoint exclusive two-stars; four complete, literal palettes in an exact-two cyclic arrangement; and exactly one genuinely cyclic opposite exclusive union. The mixed alphabet sizes are **$(4,9,9,8)$**, with the distinguished four-symbol coordinate denoted $x$, two high coordinates of width nine and one of width eight. This summary excludes **108 distinct mixed words** in that specific model. The four raw palettes are rank-tight in this profile. The calculation allows both split and co-located return panes; it does not replace the actual slices by rectangle completions.

A chart fixes one physical high label. It is **whole-frozen** if another high coordinate is constant throughout that chart across all palettes. Otherwise classify the trace by $W$, the number of actual eleven-row charts wide in $x$. In particular, $W=0$ does **not** ban a strict four-state offword in a larger chart. This partition, together with the bound $W\leq 4$ from distinct actual binary carriers, is exhaustive within the stated model.

## Proof-dependency crosswalk

| Case | Proof ingredients and scope |
| --- | --- |
| At least one whole-frozen chart | Real coordinate moves force a doubled slice on the short axis. Complete small local slice classifications and short-axis cost bounds handle the ordinary and high-cost boundaries. The locally valid size-twelve cost-eight profile is excluded by four required genuine triple-line hosts, not by pretending the source atlas is empty. Size-thirteen cost-seven and cost-eight profiles cannot achieve the required exact doubling. The remaining near-doubles are rejected by partitioning **indexed row occurrences** rather than identifying equal projected rows. |
| Unfrozen, $W=4$ | Distinct binary carriers leave just the two-long-axis distribution. Separate placements of the complete wide and double panes and the crossed-source placements fail actual size or move requirements. |
| Unfrozen, $W=3$ | Both long axes require a wide chart. The distributions $(1,1,1)$ and, up to interchanging the two long axes, $(2,1,0)$ are excluded by separate complete-pane and short-receiver budgets. |
| Unfrozen, $W=2$ | Both on the short axis, both on the same long axis, one short and one long, and one on each long axis are checked separately. The local no-repeat check is used only for complete size-twelve incidence-two charts; it is not a generic no-repeat assertion at larger size or cost. |
| Unfrozen, $W=1$, short or long | The short-wide case uses the two marked long receivers and the actual split/co-located return stocks. The long-wide case has an independent three-mark receiving-axis check: widening both literal receiving panes and reserving the protected binary carriers leaves either an incompatible full quartet or a short-axis row-price contradiction. The neighboring two- and four-mark alternatives are also covered. |
| Unfrozen, $W=0$ | An actual marked chart is either narrow size eleven or varying size twelve with incidence two. Literal carrier counting gives at most nine marks and at most five short-axis marks. The nine-mark case separates 85 actual role directions. With at most eight marks, the positive short counts one through five are covered separately. At short count zero, the full remaining inventory has 7 and 358 necessary configurations in two disjoint cases, all excluded by the corresponding literal or grade constraints. These are counts of necessary configurations, not examples or a substitute for the geometric exclusions. |

**Verification boundary.** This is a written, scoped obstruction supported by exact finite checks of its component atlases and configurations. This addendum is a proof-dependency summary, not the full C0 proof and replay release. The full C0 dependency archive is not included in the public package; its component replays are not independently reproducible from this summary alone. The attached executable covers specified checks for the **separate 107-word result** and must not be cited as verifying the 108-word obstruction. No Lean verification is asserted for this result.

The excluded case is one precise ordinary finite-trace model, not all width-nine cases, not unrestricted ordinary product dimension, and not the separate higher-order width-seven problem. The original Question 6 is not claimed solved.
