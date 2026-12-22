# Partial results on periodic replacement for rank-four, 15-point tiling stencils

**Status: PARTIAL. Greenfeld–Tao Question 10.4 remains open in this work.**  
**Problem source:** Rachel Greenfeld and Terence Tao, [*A counterexample to the periodic tiling conjecture*](https://doi.org/10.4007/annals.2024.200.1.5), *Annals of Mathematics* 200 (2024), 301–363, [§10.3, Question 10.4](https://arxiv.org/pdf/2211.15847v3#page=47).

Question 10.4 asks how few prime factors the cardinality of an aperiodic tile can have. The results below establish periodic replacement for specified finite offset sets in $\mathbb Z^4$, each of cardinality 15. They neither classify all rank-four 15-point sets nor answer the cardinality question. This note concerns Question 10.4, not the separate Question 10.7 on weak periodicity.

A **relative Boolean cover** is an exact equation $1_F*1_A=B$, where $F$ is the stated literal set of offsets, $A\subseteq\mathbb Z^4$, and $B$ is a periodic $\{0,1\}$-valued target. Periodic replacement means finding a periodic Boolean $A'$ with the **same** $B$. A given $A$ need not be periodic. When $B\equiv1$, the assertion gives a periodic tiling for that particular $F$ if it tiles at all.

## Scoped results

| Family or stencil | Established scope |
|---|---|
| Parametric four-head family | Every periodic Boolean target admitting a Boolean source has a periodic same-target source throughout the parameter range below. The original source also inherits a finite-index period subgroup in the two vertical coordinates. No horizontal support selector is assumed. |
| Mixed-five family | A real slice-capacity test distinguishes signed layer changes from realizable Boolean changes. For five specified stencils, every periodic Boolean target with a source admits a periodic replacement. Some of those stencils have actual sources with no vertical period having a nonzero first component. |
| Independent-height examples | Two exact primitive nonproduct stencils realize two and three independent ambient height directions. Ordinary axis copying can double-cover a literal target; actual dual directions give periodic same-target replacement for every periodic Boolean target on each of those two stencils. |
| Dependent-height example | One exact primitive nonproduct stencil realizes three ambient-dependent heights simultaneously. Ordinary axis copying double-covers a literal target in both orders. Packet readout and pair-graph repair give a periodic same-target source for **every** periodic Boolean target with a source on this stencil, preserving the three original positive packet readouts separately. |
| Incompatible-mate example | A literal variant of the independent-height stencil admits a source with two real sign modes for which **no shift** produces a periodic mate sum, even though both modes individually have mates. Its target has a periodic replacement; this is not an obstruction to periodic tiling. |

### Four-head families

Use $X,Y,Z,W$ for translation in the four coordinate directions and $S=XY$. The first two families use the full mask $T+X(U+S E_4+S^2E_5)$, with head widths $3,3,4,5$.

For the **parametric family**:
- $T=1+Z^2+Z^4$, $E_4=(1+Z^3)(1+W)$, and $E_5=1+Z^3+W+Z^2W^{2m}+Z^4W^{4m}$, where $m\ge1$.
- $U=1+Z^2+Z^{10}$, or $U=1+Z^2+Z^4W^{2n}$ with integers $n>2m$.

In the latter branch the possible exceptional pure first-vertical signed line occurs exactly for $m\equiv2,\ n\equiv1\pmod3$. In that branch a nonzero eligible ternary first-difference slice forces two literal reads in a Boolean row. This capacity contradiction removes the exceptional mode for actual sources. The theorem does not cover $n\le2m$.

For the **mixed-five family**:
- $T=1+Z+Z^2$, $V=W^M$, $U=1+Z+Z^2V^2$, $E_4=(1+V)(1+ZW)$, and $E_5=(1+V)+Z^hW^cT$.
- The pair and translated triple in $E_5$ are assumed literally disjoint. The canonical free-height class uses the height $(2z-hy)/\gcd(2,h)$.

That canonical class has a realizable Boolean slice change unless both $h\in\{0,-1,-2\}$ and $M\mid c$. The five fixed shapes for which full same-target replacement is proved are $(M,h,c)=(13,0,4),(13,5,0),(13,0,26),(17,0,4),(17,0,34)$. For the two tested $c=2M$ cases the original source also inherits both pure vertical periods. The class-specific capacity result is not a classification of all spectral lines at arbitrary parameters.

### Independent and dependent heights

The replay programs give literal coordinates for the independent-height stencils and the incompatible-mate variant. The dependent example is short to specify. Use $(x,y,n,t)$ with $n=z,\ t=w-z$, where $(x,y,z,w)$ are physical coordinates, and take the six planar offsets
$$
h_j=(0,0),(0,1),(1,2),(2,2),(2,1),(1,0)
$$
in that order, indexed from zero. Form six points $(j\bmod2,0,7h_j)$, six points $(a_j,0,(29,56)+14h_j)$ with $(a_j)=(2,5,4,7,6,9)$, and the three points $(0,y,84,141)$ for $y=0,1,2$.

The three genuine free-height directions are $n,t,t-n$. A Boolean fixture activates all three on actual residue screens. Both orders of ordinary $n$/$t$ copying change a target value from 1 to 2 at physical $(0,0,10,24)$, for every pair of zero-origin copy widths divisible by 168. This proves failure of those copy rules, not failure of periodic replacement. Source-chart-restricted copying repairs that fixture. The graph argument below gives the stronger result for arbitrary sources on the stencil.

## Two reusable proof steps

**Finite-dilate test.** For homogeneous ternary differences, Frobenius modulo sufficiently large primes yields exact integer dilation identities. At a complex torus character, a finite Vandermonde groups the offset terms by their scaled character values: each group must sum to zero. This describes the entire common zero set of the finite dilates as a finite union of explicit torsion cosets. The data are integer difference lattices and exact finite character sums. Laurent Nullstellensatz, removal of powers of unit-phase differences on bounded orbits, and twisted averages then split a bounded solution into bounded components with those transverse character laws.

A sufficient mate criterion is exact: there is an offset $a$ in every positive-dimensional coset's saturated lattice for which all their torsion characters send $a$ to $-1$. This is a finite simultaneous congruence test. Under it, $1_A+\tau_a1_A$ is fully periodic for every Boolean source of a periodic target on the stencil. More generally, any packet mask vanishing identically on every positive-dimensional coset has a periodic original readout. The test is not necessary for a particular source, or for periodic replacement.

**Pair-graph repair.** Suppose a positive finite mask has a periodic Boolean target and the original source has some fully periodic mate sum $1_A+\tau_a1_A$. In the actual periodic base cell, call a source bit live if it is nonconstant on the true lattice lifts of its residue. Adding a target row to its $a$-translated row gives capacity at most two, with each live occurrence consuming one. A periodic target row cannot contain exactly one live occurrence. With two, they are complementary and every other contribution to that paired row is zero. This makes a finite quotient graph with actual integer shifts on its edges. Parity of a closed walk is a character of its winding subgroup. An appropriate even finite cover makes all closed-walk parities even, so a two-colouring gives a periodic source while leaving all fixed bits unchanged.

If each positive packet's original readout is periodic, the argument applies packet by packet and preserves all of them. For the explicit dependent-height stencil the actual phase calculation gives periodic mate sums and periodic readouts for the two hex packets and the triple. Each live graph edge therefore stays in one real source screen $(n,t)\bmod7$, even if different packets use overlapping target screens. The replacement does not require separating the original source into height modes.

## Verification files

The programs are self-contained exact finite replays, not proofs of the infinite statements. Run from this directory with Node.js; they write JSON without an added newline.

    node packet-voltage-repair.js > packet-voltage-repair.json
    shasum -a 256 packet-voltage-repair.json

| Source | Expected SHA-256 of stdout |
|---|---|
| [parametric-capacity-family.js](parametric-capacity-family.js) | ea0230272b65ea169f3fc1a97dd84383d4373a61b0cfad9122885ed2f274a03c |
| [mixed-five-real-slice-switch.js](mixed-five-real-slice-switch.js) | 4d00ac5b8b783f8e0b25171d9cb4cfc862a272f38a4b52aa26debbbb906fbd9b |
| [independent-height-copying.js](independent-height-copying.js) | 8cac1fa953a6a245c652fa4e7c22a23b01e4459948f8033d1a25affbf810fd99 |
| [dependent-height-copying.js](dependent-height-copying.js) | b49fbca05ada4a0db4fdbe8cff3cb3458c1471b4c9a2a03f562b9f84d4eac5c2 |
| [packet-voltage-repair.js](packet-voltage-repair.js) | 8bebe6b7785e31ae95d8f600f856a22ccd6068eaf462c93b436bd8f9c970a562 |
| [finite-dilate-coset-mates.js](finite-dilate-coset-mates.js) | 0789491b40668086d50a935fdd576c3b569f7eb0ed0491087d83052de790bf60 |

The native packet-graph replay verifies 677,376 reconstructed cells, including fixed occupied background in overlapping output screens. The incompatible-mate replay verifies 1,139,328 native rows and 2,278,656 separate packet reads. Finite controls do not replace the unbounded arguments. **No new Lean formalization or kernel verification accompanies these results.** AI-assisted analysis and exact finite checking are not external peer review. The cited article is the source of the problem, not a publication venue for this note.
