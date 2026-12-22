# Terminating chart families in the three-dimensional Reeve Nash problem

**Status: PARTIAL.** Selected charts of the normalized toric Nash blowup in characteristic zero are treated. Original all-parameter Reeve termination remains open in this work. No new Lean verification is claimed.

**Problem source:** [Castillo, Duarte, Leyton-Álvarez and Liendo, On a Computational Approach to the Nash Blowup Problem, arXiv:2511.17862v2](https://arxiv.org/html/2511.17862v2#S4.SS2), Definition 18, §4.2, Proposition 35 and Remark 36. The [Annals paper](https://doi.org/10.4007/annals.2026.203.2.7) concerns counterexamples in dimensions four and higher.

## Scoped claims

Use the fixed lattice \(\mathbb Z^3\) and the cone over the section \((x,y,1)\) on the normal-fan side; integral affine changes lift to grading-preserving unimodular maps. The following families have been verified in the course of the research to terminate on every branch:

\[
\begin{aligned}
Q_k&=\{0\le2x\le k,\ 0\le y\le k,\ 2(x+y)\le3k-1\},\\
P_k&=\{0\le2x\le2k-1,\ 0\le y\le2k,\ x+2y\le5k-1\},\quad k\ge1.
\end{aligned}
\]

For odd \(b\ge5\), the literal CFH chart of
\[
R_b^{(\ell)}=\{0\le2x\le b+1,\ \ell\le x+2y\le2b,\ 2(x+y)\le2b+1\},\quad\ell=0,1
\]
terminates. The integral map \((X,Y)=(x-1,b-x-y)\) gives these exact sections:

| Parent | CFH section |
| --- | --- |
| \(b=4k+3,\ \ell=0,1\) | \([0,k]\times[0,2k+1]\) |
| \(b=4k+1,\ \ell=0\) | \([0,k-\tfrac12]\times[0,2k]\) |
| \(b=4k+1,\ \ell=1\) | \(P_k\) |

The latter cut is active, not a box. In particular the floor-zero case does not replace the sloped floor \(x+2y\ge0\) by \(y\ge0\).

The stable \(P_k\) fan at \(k\ge4\) has eight charts: five anchored boxes, one fixed corner with a four-chart unimodular successor fan, one terminating half-width slope-one rail, and one \(Q_k\). The three initial fans have 3, 6 and 8 charts. The unbounded \(Q_k\) reduction has 45 normalized broad types, 150 mod-four residue states and 1,144 chart records (146 returning caps, 454 boxes, 544 thin exits). The doubled width \(n\) on any broad continuation satisfies \(-4\le 2n'-n\le1\); a separate finite collar check is necessary. Thin exits were matched to proved lattice rails and boxes, not declared terminating merely for small width.

The historical finite-graph receipt is included as a summary: 851 first-entry pairs and 63 initial small Q roots, 882 canonical roots, 1,652 expanded cones, 13,603 charts and 767 terminal targets. The independent check covered 2,235,316 minimum-exponent inequalities and exact area tilings. **The full historical graph and full replay are not included in this package**, so these counts are a record of past work rather than a standalone reproducible all-parameter certificate.

Separate selected paths of the broader roof grammar still reach ordinary diamonds \(D_j=\{x,y\ge0,2x+y\le j,x+2y\le j\}\) cofinally. These are unresolved dependencies, not termination proofs. Marked return paths may repeatedly increase then repay determinant rank, and different chart paths may reach the same normalized endpoint with different placements or orientations. No inference to all children, to all Reeve parameters, or to the original open question is made.

## Included reproducibility

The included finite replay uses the exact normal-fan algorithm to check twelve CFH chart matches at b=5,7,9,11,13,15 on both floors, the first-fan chart counts for P1–P5 including three literal P-to-Q maps, and the fixed corner's four unimodular charts. It does not replay the entire unbounded classification, historical finite graph or all auxiliary rails/boxes. No new Lean proof, publication novelty, or peer review is claimed.
