# Daniely–Shwartz dimension of product classes: a finite-trace obstruction

**Status: PARTIAL.** A research note by Yuanhongde Wang, 22 December 2026. It does not answer the unrestricted Daniely–Shwartz (DS) branch of Open Question 6.

## Source and scope

Steve Hanneke, Shay Moran and Tom Waknine, [*Open problem: Direct Sums in Learning Theory*](https://proceedings.mlr.press/v247/hanneke24c.html), COLT 2024, PMLR 247, pp. 5325–5329, [Open Question 6 on PDF p. 4](https://proceedings.mlr.press/v247/hanneke24c/hanneke24c.pdf#page=4). The [companion paper's Definition 14](https://proceedings.mlr.press/v247/hanneke24b/hanneke24b.pdf#page=9) defines the DS pseudocube convention.

The [technical note](NOTE.md) gives a conditional exclusion in a finite coloured-trace subcase of the **ordinary** (`DS_1`) product problem. The fixed profile has four mixed-coordinate alphabet sizes `(4,9,9,8)`, 107 distinct mixed words, four colours in a cycle, one genuine cyclic opposition, and no whole slice frozen on another high coordinate. Under the explicitly listed structural inputs, no size-eleven slice can be wide in the distinguished four-symbol coordinate. This does not rule out the same profile without a wide size-eleven slice. It gives no resolution of the ordinary unrestricted product question, the separate higher-order width-seven problem, or the other dimension parameters in Question 6.

## Verification

- **Written argument:** the conditional global argument is in [NOTE.md](NOTE.md), with scope and local inputs distinguished.
- **Exact finite replay:** [verification/replay.mjs](verification/replay.mjs) is standalone JavaScript. Run `node verification/replay.mjs --stock-only` for the small integer checks; omit the switch for the archived literal chart checks as well.
- **Lean:** no Lean proof or Lean build is included or claimed for this finite-trace result. Exact replay is not formal proof of the full source question.

AI-assisted research. No external peer review or endorsement is claimed. The separate [Natarajan-dimension report](https://github.com/zianyan233/product-natarajan-dimension-exact) addresses a different parameter and is not modified here.

## Companion zero-defect results

[C0 summary](C0-SUMMARY.md) records the exclusion of the 108-word raw model under its exact hypotheses, including the scope limits and the dependency archive that is not included in this update.
