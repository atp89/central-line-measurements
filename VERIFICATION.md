# Proof verification record

The review used the previous project arguments and the raw Newtonian equations. Independent here means a separate derivation or a distinct computation by the same AI assistant. There was no independent human referee. The substantial Lean results are stated separately from the written and computational parts below.

## Findings and scope corrections

| Issue tested | Resolution |
|---|---|
| Can a discontinuous geometry selector avoid the dimension bound? | On a sequence of positive interior heights one list recurs. A kernel vector with zero height component uses velocity changes of the square root of the height. With nonzero height component use a linear change. Both contradict the same local constants. |
| Does equality at a finite threshold belong to the lower count? | No. Keep the rival velocity unchanged on the recurring sequence. Its speed remains admissible even at exact equality. The count is 2N at equality. |
| Does the proof work with a list fixed in advance for every nearby position? | The smaller bound requires the geometry. A separate slice fixing the first gap forces 4N−6 for a fixed list. A matching star construction omits the far endpoint in the third and fourth readings. The two mass moments determine the missing entry. |
| Does existence of five tests under every finite cap imply uniformity for all velocities? | That inference alone would leave a gap. The axial comparison bounds shape deviation, the left third controls height times speed, and the nonzero linear term of the outer fourth then bounds speed. Section 6 proves this for either exceptional triple. No unrestricted implication is asserted for the two four-body examples. |
| Could a projective direction have the wrong sign? | The two-form test and the six-body computation require a strictly positive common value. A zero value cannot be rescaled to one. The pole at 8 is exactly such a zero. |
| Do polynomial sign certificates miss boundary points? | The asymmetric proof treats equal gaps, the joining value 1/6 and the split at twice the shape variable explicitly. The singular corner is excluded by rank. Four-body denominators are tested on the open interval, excluding collisions. |
| Could the reflected cases or singular panels hide an exception? | All labeled subsets are checked for coverage. Exactly 18,076 are singular. Of the 124,430 regular panels, 130 require the last calculation. Reflection has ten fixed panels and 60 two-element orbits there. |
| Does any single fourth suffice with N−2 seconds for N at least five? | No regular such panel is rival-free. Three mixed sign choices suffice to prove the obstruction. The double flip becomes coherent at four bodies, so the argument stops there. |

## Lean 4

The 32 theorem declarations in [Solution.lean](Solution.lean) use only Init. All 32 [axiom reports](verification/axioms.log) list only propext, Classical.choice and Quot.sound. No custom axiom, sorry, native decision procedure or opaque supporting assumption occurs in Solution. The independent [Challenge](Challenge.lean) states the 20 comparison targets with intentional placeholders. The quantified inverse-square-root hypothesis is explicit wherever used. The order and characteristic hypotheses are satisfied by the real field.

The default [build](verification/finalbuild.log) succeeded. The host prevented the isolated Comparator process from starting, as the [sandbox log](verification/sandbox.log) records. The [local comparison](verification/localcmp.log) and [additional checks](verification/paranoid.log) used Lake's explicit unsandboxed mode on this locally authored, dependency-free Lean project. The default kernel, Lean paranoid, lean4lean, nanoda, con-leche and con-ron accepted the comparison export. This checks proof terms and correspondence to the statements without the isolation guarantee. Palomar must still rebuild the public commit in its environment.

| Target in CentralLine | Manuscript | Exact formal scope |
|---|---|---|
| `endpointDeletion` | Section 3.3 | The two mass moments determine the missing extreme entry and the common value on all remaining sites. |
| `normalForm` | Section 4.1 | A nonrotating common solution lies in the prescribed direction and its scale satisfies the common-value identity. |
| `levelTest` | Section 4.1 | A regular pair admits a rival exactly when the test polynomial is positive. |
| `cappedPair` | Section 4.1 | With arbitrary linear velocity coordinates, a rival obeying the inclusive squared cap exists exactly when all cleared inequalities and the positivity test hold. |
| `cutTest` | Section 4.1 | For a square and a general form, the rival is absent exactly when the latter vanishes on the null line of the former. |
| `exceptionalMass` | Section 4.1 | The outer acceleration relation turns the left null cut into the first exceptional mass equation. |
| `symmetricClassification` | Section 5 | Among the six symmetric quadratics some regular pair excludes every rival exactly when three times the middle mass equals one. |
| `escapeEstimate` | Section 6 | Small quadratic correction, nonvanishing linear slope and bounded output bound the free velocity component. |
| `twoArms` | Section 7, Proposition 6 | Given the sign branches, the mixed negative value and positive affine slope leave precisely the aligned solutions as possibilities. |
| `offsetObstruction` | Section 7, Proposition 7 | A simple coherent offset root yields a different root on that branch or a root on one of the three mixed branches. |
| `twoLevels` | Section 8 | Two distinct positive common values on one affine chart give a noncoherent level-one solution for homogeneous quadratics. |
| `star_term` | Section 3, Lemma 3 | The single-flip change simplifies to the star formula for an inverse-power force. |
| `strict_term` | Section 3, Lemma 3 | The signed change is strictly negative under the exterior-site inequalities. |
| `no_flip` | Section 3, Lemma 3 | A vanishing sum of nonpositive contributions forces every contribution to vanish. |
| `axial_branch` | Section 3.2 | The limiting fourth row reduces to the negative axial comparison when connected seconds vanish. |
| `gap_adj` | Section 5 | In the normalized gap and adjacent-fourth case, the two rival coordinates lie in the stated intervals. |
| `chord_adj` | Section 5 | For the chord second and adjacent fourth, the offset has magnitude at most two. |
| `fourths` | Section 5 | The normalized outer and adjacent fourths force squared coordinates at most four and one. |
| `low` | Section 5 | The second numerator strictly beats the comparison bound on the lower side of the pole. |
| `high` | Section 5 | The first numerator strictly beats the comparison bound on the upper side of the pole. |

The 12 further theorem declarations are supporting lemmas. Lean does not formalize differentiation of the Newtonian flow, the full rank and compactness arguments, the complete rational-function comparison of every speed, or the topology and large enumerations in Section 8. In particular the full sharp-count theorem and the arbitrary-gap classification are mixed written and computational results. Their formal algebraic components alone are eligible for the indicated comparison.

## Exact and adversarial calculations

* [forces.py](checks/forces.py) differentiates the pair forces in inertial coordinates with symbolic rational arithmetic. It checks the three symmetric fourth rows, the general chord coefficients, reflection and both four-site geometries. For the latter the actual accelerations enter the fourth derivative. All four arm sign assignments are reduced separately modulo each defining polynomial. The two isolated roots are approximately 0.606429343 and 0.271653652. Only the exact roots are used.
* [fixed.py](checks/fixed.py) differentiates the inertial variational equation along the rotating orbit using time derivatives of its matrix. It independently gives ranks 6, 6, 6 and 18 for the proposed fixed lists. The negative control omitting the middle site instead of the extreme endpoint has rank 4 on the symmetric triples. See [fixed.log](verification/fixed.log).
* [asym.py](checks/asym.py) reconstructs fourths from pair slopes. It uses integer polynomials in the shape variable and the mass chart. The script's r is the paper's gap ratio t, and its t is the paper's v. The resulting [nonzero coefficient table](checks/expected/asym_coefficients.csv) permits a direct sign audit. Cleared factors are exact divisions. The three exceptional-chart expansions have 193, 199 and 194 positive terms.
* [forms.py](checks/forms.py) reconstructs the six-site equations by direct acceleration, jerk and snap calculations. [alt.py](checks/alt.py) enumerates panels and verifies the leading-form rank conditions with [rank.cpp](checks/rank.cpp). A channel such as 413 means the fourth of pair 13. The Jacobian uses the row sums of the Hessian at all increments one. Bareiss divisions are checked for zero remainder. The prime is 1,000,003. Integer matrix products modulo that prime and their differences fit signed 64-bit arithmetic. A full modular rank is sufficient. No singularity conclusion is inferred from low modular rank.
* [check.py](checks/check.py) checks coverage against all subsets of the 30 channels and checks every rational weight in [pure.csv](checks/pure.csv) by positivity of the leading minors. The input weights are candidate witnesses, never a trusted classification. The certificate accounts for 1,071 individual rows and 95 combinations. The remaining 130 panels go to elimination.
* [check6.py](checks/check6.py) starts from only the remaining labels and the masses. It rebuilds the quadratics by polarization in a chart different from the earlier trace computation. [eliminate.cpp](checks/eliminate.cpp) checks divisibility before each exact integer division. Multiplication matrices are checked for commutation, the defining relations, row identities and cyclicity. A degree-preserving square-free modular image proves simple roots. The characteristic polynomials in [polynomials.csv](checks/expected/polynomials.csv) have descending coefficient order. Positive scalings preserve their signs.
* [brackets.py](checks/brackets.py) is a short second check of the only root-count inequality needed by the theorem. Two rational intervals per polynomial have disjoint interiors and strictly positive endpoints with opposite values at each pair of endpoints. Horner evaluation uses integers. This proves at least two positive levels without relying on the recursive root counter. It still relies on the derivation of the characteristic polynomial. See the [intervals](checks/expected/brackets.csv) and [result](verification/brackets.log).
* [compare6.py](checks/compare6.py) cross-checks the full signed counts against a prior Hermite trace computation in a different chart. The prior counts are a regression reference only. They are never used to generate the new characteristic polynomials. All 70 classes and 130 labeled panels agree. There are 1,560 nonrotating launches counted with panel multiplicity in these 130 panels, not a count of distinct velocities across the full enumeration.

The [complete replay](verification/replay.log) regenerated all four main tables byte for byte. The final result is one explicit six-site obstruction. It leaves the numerical value of its least cap and the classification at general N open.
