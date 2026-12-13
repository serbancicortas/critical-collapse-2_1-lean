# Errata and deviations

This record compares the Lean development with Serban Cicortas and Igor Rodnianski, *On critical collapse in the (2+1)-dimensional Einstein-scalar field system*, arXiv:2612.15843v1, and Serban Cicortas, *Weak cosmic censorship for the circularly symmetric Einstein-scalar field system in 2+1 dimensions*, arXiv:2605.19143v2. An erratum is a printed assertion that is false as stated. Differences in formulation and steps left to the reader, as is customary in a research paper, are recorded as deviations.

The formalization found no errors in the paper. The differences below are of the kind a formalization introduces. Lean fixes a concrete formulation, including a double-null gauge, explicit constants and hypotheses, and specific choices where the paper asserts existence. It supplies steps the paper leaves to the reader and states estimates the paper gives by reference. A few entries identify bounds or domains that suffice for Theorem 1.1 and explain how they differ from the versions in the paper. The 20 verified Lean theorem statements cover Theorem 1.1 and its positive-parameter branch, Propositions 2.1 and 3.1–3.2, Lemma 4.1 and the characterization of $\phi_a$, Propositions 4.1–4.2, 5.1–5.2 and 6.2–6.6, the finite-cone applications of the companion results, and classical continuation. Their only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## How to read this record

The table has one row per numbered entry. The location gives the theorem, proposition, or proof passage in the cited version. The kind describes the difference, and the Lean column names the declaration, with representative declarations for entries that group several proof steps. Entries 1–26 concern the critical collapse paper. WCC 1 and WCC 2 concern the companion paper.

| Entry | Location | Kind of difference | Lean declaration |
| --- | --- | --- | --- |
| 1 | Theorem 1.1 | Fixed gauge and centre profile | `mainTheorem_doubleNull_centre` |
| 2 | Theorems 1.1(3) and 1.2, §7 | Concrete exterior perturbation | `bpRoot` |
| 3 | Definitions 2.2–2.4, Proposition 2.1 | Boundary derivatives and local existence | `localExistenceAtCenter` |
| 4 | Proposition 3.1 | Singularity criterion and explicit estimates | `regionIExistence` |
| 5 | Proposition 3.2, Remark 3.1 | General real parameter and comparison class | `garfinkleSolves`, `garfinkleUnique`, `garfinkleBounds` |
| 6 | §4.1.4, Lemma 4.1 | Integral definition and matching data | `phiACharacterization`, `phiAEstimates` |
| 7 | Proposition 4.1 | Joint solution and cone traces | `regionIIExistence` |
| 8 | Proposition 4.2 | Explicit regularity hypotheses | `regionIIEnergyEstimate` |
| 9 | Proposition 5.1 | Trace hypotheses and exterior extension | `mainPropositionExteriorRegion` |
| 10 | Proposition 5.2 | Auxiliary existence and uniform bounds | `mainPropositionAuxiliaryExteriorRegion` |
| 11 | Propositions 6.2–6.6, §7 | Order of smallness choices | `mainNoncollapsingProposition`, `mainTheorem_doubleNull_centre` |
| 12 | Proposition 6.2 | Common data interval and convergence rate | `mainNoncollapsingProposition` |
| 13 | Proposition 6.3 | Joint data and equal-radius comparison | `regionIEpsilonProposition` |
| 14 | Proposition 6.4 | First-strip charts and comparisons | `regionIIEpsilonPart1Proposition` |
| 15 | Proposition 6.5 | Closed strip, point pairing, and remainder | `regionIIEpsilonPart2Proposition` |
| 16 | Proposition 6.6 | Uniform comparison strip | `exteriorRegionEpsilonProposition` |
| 17 | Proof of Proposition 6.1 | Classical continuation | `classicalContinuation` |
| 18 | §1 | Steps supplied in the proof | `bpRoot`, `massGap_finiteCone`, `mainTheorem_doubleNull_centre` |
| 19 | §2 | Steps supplied in the proof | `localExistenceAtCenter` |
| 20 | §3 | Steps supplied in the proof | `garfinkleSolves`, `regionIExistence` |
| 21 | §4 | Steps supplied in the proof | `phiAEstimates`, `regionIIExistence` |
| 22 | §5 | Steps supplied in the proof | `mainPropositionAuxiliaryExteriorRegion`, `mainPropositionExteriorRegion` |
| 23 | §6 | Steps supplied in the proof | `mainNoncollapsingProposition`, `regionIIEpsilonPart1Proposition`, `exteriorRegionEpsilonProposition` |
| 24 | §7 | Steps supplied in the proof | `mainTheorem_doubleNull_centre` |
| 25 | Proof of Proposition 6.3 | Region I estimates given by reference | `regionIEpsilonProposition` |
| 26 | Proposition 6.4 and its proof | Region II estimates given by reference | `regionIIEpsilonPart1Proposition` |
| WCC 1 | Theorem 1.2 and §3 | Finite-cone mass gap | `massGap_finiteCone` |
| WCC 2 | Theorem 1.1, Proposition 6.1 and §§6–7 | Finite-cone trapping argument | `bpRoot`, `mainTheorem_doubleNull_centre` |

## On critical collapse in the (2+1)-dimensional Einstein-scalar field system

### Errata

None.

### Deviations

#### Formulation of the statements

1. **Theorem 1.1, Definition 2.3 and §7.** Lean states the theorem for classical $C^3$ maximal developments of $C^3$ data on the finite-cone quotient. The initial cone is $u=0$ with $r=v/2$, and its domain of dependence is $T=\{0\le u\le v\le 2r_{\mathrm{in}}\}$. Maximality is with respect to extension in this class. At fixed $n\ge4$ and $\Lambda<0$, the theorem gives a family for each $0<r_{\mathrm{in}}<r_0$ and then chooses the $\lambda$ interval. The family shares a cone and radial interval, has $C^3$ bounds uniform for almost every $\lambda$, and is continuous in the $C^2$ norm.

   For $\lambda<0$, the development fills $T$. For $\lambda=0$, there are no trapped circles and the singular boundary contains the outgoing null segment from just beyond $b_\Gamma$ to the cutoff. This gives the paper's $\mathcal B_0\ne\varnothing$. For $\lambda>0$, trapping means $\partial_v r<0$ somewhere. The central null part is empty, the spacelike part is nonempty, and $r\to0$ at each missing boundary point. Distinct points of the spacelike part satisfy $\Delta u\,\Delta v<0$, and its closure contains the missing boundary. The fixed gauge gives all three branches a common domain for stating these conditions. The theorem also records the exact centre profile from Proposition 3.1, $\phi_\Gamma=-\sqrt{(2n-1)/(2n)}\log\tau$, with $\tau$ the proper time remaining to $b_\Gamma$. This expresses the dependence on $n$ analytically, including $c^2=7/8$ for $n=4$, the case compared with the numerical examples in the paper. [MainTheoremDoubleNullCentre.lean](../CriticalCollapse/Main/MainTheoremDoubleNullCentre.lean) · [IsLocallyNaked.lean](../CriticalCollapse/Model/IsLocallyNaked.lean) · [HasSpacelikeOnlySingularity.lean](../CriticalCollapse/Model/HasSpacelikeOnlySingularity.lean)

   *Effect on the paper's results: none.*

2. **Theorem 1.1(3), Theorem 1.2 and §7.** Lean fixes a background with the paper's singular centre and limiting Hawking mass along its past cone. It adds $\lambda\chi_5$ to the scalar data, with the exponent-five profile $\chi_5$ supported in the exterior. For each $\lambda>0$ it gives existence and uniqueness of the maximal classical $C^3$ development. The same centre point is a first singularity, trapped circles accumulate there, and the singular boundary is nonempty with an empty central null part. The profile makes the exterior-supported perturbation linear in $\lambda$ concrete at the regularity used in the main theorem. Theorem 1.1 gives the full spacelike boundary conclusion for the assembled family. [BpRoot.lean](../CriticalCollapse/Section6/BpRoot.lean)

   *Effect on the paper's results: none.*

3. **Definitions 2.2–2.4 and Proposition 2.1.** Lean takes derivatives within closed regions and radial intervals, including one-sided derivatives at the edges. It gives a positive width threshold, expresses smoothness by requiring the classical solution conditions at every finite order $k\ge2$, and states uniqueness as equality on the centre triangle. These choices make the boundary derivatives and the meaning of smoothness explicit on the same closed triangle as in the paper. [LocalExistenceAtCenter.lean](../CriticalCollapse/Section2/LocalExistenceAtCenter.lean) · [FamilyRegularity.lean](../CriticalCollapse/Data/FamilyRegularity.lean)

   *Effect on the paper's results: none.*

4. **Proposition 3.1.** Lean states the singularity criterion as $|\phi(u,u)|\to\infty$ as $u\to0^-$. It gives the energy, radius, scalar, and lapse estimates with a common bound constant and states the inverse-radius estimate off the centre. The absolute value handles both signs allowed by the range for $c^2$. The weight is finite where $r>0$. [RegionIExistence.lean](../CriticalCollapse/Section3/RegionIExistence.lean)

   *Effect on the paper's results: none.*

5. **Proposition 3.2 and Remark 3.1.** Lean gives separate statements for the exact $\Lambda=0$ solution, uniqueness in the centre-normalized classical $C^2$ class, and derivative bounds. All three take real $c$. The bounds use $|c|$ for the scalar and $c^2$ for the log-lapse. This uses the general formulation already given in Remark 3.1 and recovers the constant-one bounds on the range of the proposition. The comparison class states explicitly which solutions are compared. [GarfinkleSolves.lean](../CriticalCollapse/Section3/GarfinkleSolves.lean) · [GarfinkleUnique.lean](../CriticalCollapse/Section3/GarfinkleUnique.lean) · [GarfinkleBounds.lean](../CriticalCollapse/Section3/GarfinkleBounds.lean)

   *Effect on the paper's results: none.*

6. **§4.1.4 and Lemma 4.1.** Lean defines $\phi_a$ by integrating its prescribed derivative from the matching curve. For continuous transport data it proves the differential equation, initial value, and uniqueness on each half-open slice. The estimate names the smooth Region I solution and the matching-curve bounds it uses. Both statements take $c>0$, the root used in the collapse construction. The integral gives a concrete representative of the solution specified by the transport problem. [PhiA.lean](../CriticalCollapse/Section4/PhiA.lean) · [PhiACharacterization.lean](../CriticalCollapse/Section4/PhiACharacterization.lean) · [PhiAEstimates.lean](../CriticalCollapse/Section4/PhiAEstimates.lean)

   *Effect on the paper's results: none.*

7. **Proposition 4.1 and §4.2.** Lean gives the continuation, the $C^3$ chart at $C_0^-$, the final A1–A4 bootstrap bounds, and the pointwise estimates for the same solution. It uses the positive root $c$ and states the cone traces at $k=3$, with the top mixed derivatives read from the field equations. This is the choice of root in the subsequent construction, and the explicit traces are the inputs for Proposition 5.1. [RegionIIExistence.lean](../CriticalCollapse/Section4/RegionIIExistence.lean)

   *Effect on the paper's results: none.*

8. **Proposition 4.2.** Lean uses $c>0$ and assumes smoothness in Region I, classical $C^2$ regularity on its union with the integration triangle, positive radius on that triangle, and the matching-curve bounds. It concludes the two displayed energy inequalities. These are the conditions used to form the error equation and integrate it on the indicated triangle. [RegionIIEnergyEstimate.lean](../CriticalCollapse/Section4/RegionIIEnergyEstimate.lean)

   *Effect on the paper's results: none.*

9. **Proposition 5.1.** Lean takes the past-side solution on a domain containing one-sided rectangles at the cone. The trace coefficient and trace bound are explicit inputs to the smallness thresholds. The extension matches the transverse derivatives and has positive outgoing radius derivative, which excludes trapping there. The rectangles give a domain for the one-sided derivatives, and the explicit thresholds can be applied to the traces from Region II. The locally naked conclusion is stated in Theorem 1.1 for the solution obtained by joining the interior and exterior. [MainPropositionExteriorRegion.lean](../CriticalCollapse/Section5/MainPropositionExteriorRegion.lean)

   *Effect on the paper's results: none.*

10. **Proposition 5.2 and §§5.1.2–5.1.3.** Lean states existence of a positive-radius auxiliary solution with the prescribed characteristic data and uniform bootstrap, residual, and pointwise bounds. The weights satisfy $1<\delta_1<\delta_2<c^2+1$. At $\delta_1=\delta_2=c^2+1$ the statement gives the endpoint forms of the radius and log-lapse bootstrap bounds (A1 and A2) and the residual bound. The two energy bounds (A3 and A4) are independent of these weights. Specifying the trace bounds and the weights makes the dependence of the constants explicit, including their uniformity in the truncation parameter $\epsilon$. The paper defines the auxiliary solution as unique. The Lean proposition states existence because the exterior limit used in Theorem 1.1 needs a solution at each truncation with these uniform bounds. [MainPropositionAuxiliaryExteriorRegion.lean](../CriticalCollapse/Section5/MainPropositionAuxiliaryExteriorRegion.lean)

    *Effect on the paper's results: none; this is the version used in the proof of Theorem 1.1.*

11. **Propositions 6.2–6.6 and §7.** Lean fixes a bound for the background and an admissible loss parameter $\eta$ before the cone and widths, and chooses the perturbation window after the cone and radius are fixed. In the final assembly, a common exterior width works for §§5 and 6 as the initial cone moves toward the centre endpoint. With a cutoff in that width, the intermediate value theorem realizes each sufficiently small prescribed $r_{\mathrm{in}}$. This order makes the dependence of the smallness thresholds explicit and gives the three branches data on a common cone. [MainNoncollapsingProposition.lean](../CriticalCollapse/Section6/MainNoncollapsingProposition.lean) · [MainTheoremDoubleNullCentre.lean](../CriticalCollapse/Main/MainTheoremDoubleNullCentre.lean)

    *Effect on the paper's results: none.*

12. **Proposition 6.2.** Lean gathers the regional estimates, the induced $C^3$ data on one closed radial interval, and regularity of every maximal classical $C^3$ development of the perturbed data. It states the $C^2$ convergence as a bound of order $\epsilon$. The estimates on the second strip and on the exterior use the remainder and comparison domain in entries 15 and 16. The common interval and explicit rate give continuity at $\lambda=0$ in Theorem 1.1 when $\lambda=-\epsilon$. [MainNoncollapsingProposition.lean](../CriticalCollapse/Section6/MainNoncollapsingProposition.lean)

    *Effect on the paper's results: none.*

13. **Proposition 6.3.** Lean states the centre data, terminal-cone data, positivity of the outgoing radius derivative, and double-null and Bondi estimates for the same Region I fields. The initial-cone comparison pairs points at equal area radius and gives a $C^2$ rate of order $\epsilon$. Pairing by radius compares the two induced data functions in their common radial variable. Entry 25 describes the lapse bounds for the prescribed data. [RegionIEpsilonProposition.lean](../CriticalCollapse/Section6/RegionIEpsilonProposition.lean)

    *Effect on the paper's results: none.*

14. **Proposition 6.4.** Lean uses compatible centre and power charts, with the real index $n_\epsilon$ on a common small perturbation interval. It states the difference bootstrap bounds and the weighted Bondi $C^2$ differences. On the initial cone it gives an equal-radius comparison at rate $\epsilon$ through order two. The exponent is determined by $c_\epsilon$, and the chart compatibility lets the proof use the same fields in the continuation and initial-data comparison. Entry 26 gives the scope of the quantitative outgoing and interior Bondi bounds. [RegionIIEpsilonPart1Proposition.lean](../CriticalCollapse/Section6/RegionIIEpsilonPart1Proposition.lean)

    *Effect on the paper's results: none.*

15. **Proposition 6.5, equations (6.46)–(6.51).** Lean states classical $C^3$ regularity on the closed strip through $\widetilde V=0$, with matching at the seam and explicit higher outgoing estimates. The strip differences pair $(u,\widetilde V(V))$ with $(u,V)$, so the points share the original outgoing label. The printed formulas compare at a common numerical value of the two coordinates. On the initial cone Lean compares at equal area radius. These identifications make the seam comparison and the comparison of the induced data explicit.

    Four Bondi difference families use the remainder $\epsilon|\widetilde V_\epsilon|^{1/2}|u|^{-20}$. They are the bounds for $\gamma$ and its radial derivatives, the positive-order radial derivatives of $\overline\gamma$ and $\phi$, and the first radial derivative of $n\phi$. The printed remainder has the first power of $|\widetilde V_\epsilon|$. The square-root bound suffices on the thin strip for the comparison used in Theorem 1.1. [RegionIIEpsilonPart2Proposition.lean](../CriticalCollapse/Section6/RegionIIEpsilonPart2Proposition.lean)

    *Effect on the paper's results: none; this is the version used in the proof of Theorem 1.1.*

16. **Proposition 6.6.** Lean gives existence through the mapped endpoint $\widetilde V(V_0)$. It gives the difference bounds on $[u_{\mathrm{in}},u_\epsilon]\times[0,V_\sharp]$, with $V_\sharp\le\widetilde V(V_0)$ chosen independently of $\epsilon$. The perturbed $\widetilde V$ and background $V$ are matched at the same coordinate value on this strip. Initial-cone $C^2$ convergence is also stated on the strip, using equal area radius. The mapped endpoint is smaller than the original $V_0$. The paper likewise shrinks the comparison width and uses $V_0$ again for the reduced cutoff. The separate symbol makes clear that both solutions are defined throughout the comparison strip, which suffices for the common data interval in Theorem 1.1. [ExteriorRegionEpsilonProposition.lean](../CriticalCollapse/Section6/ExteriorRegionEpsilonProposition.lean)

    *Effect on the paper's results: none; this is the version used in the proof of Theorem 1.1.*

17. **Proof of Proposition 6.1.** Lean applies the finite-cone mass gap with $C^3$ data in the classical $k=2$ development class. A separate continuation theorem upgrades the full-triangle development to the classical $C^3$ class, including the centre and the top vertex, under the hypothesis that the radial data are $C^{3,\alpha}$ with $\alpha>1/2$. The paper discusses area-radius $H^4$ regularity in the companion paper's Sobolev convention. The Hölder condition gives the modulus needed to control third derivatives at the centre in the classical formulation. The constructed data meet it, so the continuation suffices for the negative branch of Theorem 1.1. [ClassicalContinuation.lean](../CriticalCollapse/WCC2/ClassicalContinuation.lean) · [MassGapFiniteCone.lean](../CriticalCollapse/WCC2/MassGapFiniteCone.lean)

    *Effect on the paper's results: none; this is the version used in the proof of Theorem 1.1.*

#### Steps supplied by the formalization

Each entry groups examples from one section. The construction follows the paper through the centre, the region near the cone, and the exterior. It uses the auxiliary solutions and backward evolution in the exterior, and joins the backward solution to the future development in the negative branch. [MainPropositionExteriorRegion.lean](../CriticalCollapse/Section5/MainPropositionExteriorRegion.lean) · [ClassicalContinuation.lean](../CriticalCollapse/WCC2/ClassicalContinuation.lean) · [MainTheoremDoubleNullCentre.lean](../CriticalCollapse/Main/MainTheoremDoubleNullCentre.lean)

18. **§1, Theorem 1.1 and the proof overview.** Lean checks the perturbation's regularity across its support cutoff, initializes the positive-branch estimates, and proves near-centre Hardy and transport bounds for the mass-gap argument. It also shows how the branches join in $C^2$ at zero. [BpRoot.lean](../CriticalCollapse/Section6/BpRoot.lean) · [MassGapFiniteCone.lean](../CriticalCollapse/WCC2/MassGapFiniteCone.lean) · [MainTheoremDoubleNullCentre.lean](../CriticalCollapse/Main/MainTheoremDoubleNullCentre.lean)

    *Effect on the paper's results: none.*

19. **§2, Proposition 2.1 and the Bondi-coordinate equations.** Lean derives constraint propagation, the centre derivative recursions, and the radial wave energy estimate. It supplies the iteration and uniqueness argument and the Bondi conversion identities on increasing-radius slices. [LocalExistenceAtCenter.lean](../CriticalCollapse/Section2/LocalExistenceAtCenter.lean)

    *Effect on the paper's results: none.*

20. **§3, Propositions 3.1–3.2.** Lean checks the Garfinkle formulas and their derivative bounds, controls the Region I energy fluxes, and closes the bootstrap. It derives the weighted second and third derivatives of the radius, lapse, and scalar from the centre data and field equations. [GarfinkleSolves.lean](../CriticalCollapse/Section3/GarfinkleSolves.lean) · [RegionIExistence.lean](../CriticalCollapse/Section3/RegionIExistence.lean)

    *Effect on the paper's results: none.*

21. **§4, Lemma 4.1 and Propositions 4.1–4.2.** Lean derives the incoming derivative asymptotic for $\phi_a$ and the integral estimates used in the bootstrap. It commutes the equations for higher radius and scalar derivatives and takes the one-sided limits at $C_0^-$. [PhiAEstimates.lean](../CriticalCollapse/Section4/PhiAEstimates.lean) · [RegionIIExistence.lean](../CriticalCollapse/Section4/RegionIIExistence.lean)

    *Effect on the paper's results: none.*

22. **§5, Propositions 5.1–5.2.** Lean gives the induction on outgoing radius derivatives of the auxiliary data, the weighted energy estimate for the commuted scalar field, and the higher-order pointwise difference estimates for the auxiliary limit. [MainPropositionAuxiliaryExteriorRegion.lean](../CriticalCollapse/Section5/MainPropositionAuxiliaryExteriorRegion.lean) · [MainPropositionExteriorRegion.lean](../CriticalCollapse/Section5/MainPropositionExteriorRegion.lean)

    *Effect on the paper's results: none.*

23. **§6, proofs of Propositions 6.1–6.6.** Lean checks the extra outgoing derivative and third-derivative trace matching of the terminal-cone data. It closes the first-strip difference estimates, transports the Bondi differences to $C_0^-$, matches the scalar derivatives at the exterior corner, and proves the parameter-continuity estimates for the common data. [MainNoncollapsingProposition.lean](../CriticalCollapse/Section6/MainNoncollapsingProposition.lean) · [RegionIIEpsilonPart1Proposition.lean](../CriticalCollapse/Section6/RegionIIEpsilonPart1Proposition.lean) · [ExteriorRegionEpsilonProposition.lean](../CriticalCollapse/Section6/ExteriorRegionEpsilonProposition.lean)

    *Effect on the paper's results: none.*

24. **§7, zero branch.** Lean checks that the interior and exterior form a classical $C^3$ solution across the matching cone and identifies its finite-cone maximal development in the gauge of Theorem 1.1. [MainTheoremDoubleNullCentre.lean](../CriticalCollapse/Main/MainTheoremDoubleNullCentre.lean)

    *Effect on the paper's results: none.*

#### Estimates given by reference

25. **Proof of Proposition 6.3.** Lean spells out the Region I estimates that the paper invokes with $c$ replaced by $c_\epsilon$. The applicable lapse bounds include a term on $v>u_\epsilon$, and the statement gives the double-null and Bondi estimates. The extra term accounts for scaling the scalar while keeping the radius fixed on the terminal cone. [RegionIEpsilonProposition.lean](../CriticalCollapse/Section6/RegionIEpsilonProposition.lean)

    *Effect on the paper's results: none.*

26. **Proposition 6.4 and its proof.** Lean states first-order estimates and classical $C^3$ regularity in the power chart $V^\epsilon$. It gives the quantitative higher outgoing estimates, including the second outgoing radius derivative, in the renormalized coordinate $\widehat V$ on either side of $v=u_\epsilon$. That coordinate incorporates the terminal-cone lapse contribution when applying the Region II estimates with perturbed parameters.

    The paper describes weighted $C^3$ Bondi bounds throughout the first strip. Lean includes interior bounds for $\overline\gamma_\epsilon$ and $\partial_u\phi_\epsilon$, scalar bounds through three radial derivatives on the initial cone, and the six Bondi $C^2$ difference families on the strip. The full interior family of individual $C^3$ Bondi bounds is outside this statement. The bounds stated here suffice for matching the strips and for the initial-data comparison in Theorem 1.1. [RegionIIEpsilonPart1Proposition.lean](../CriticalCollapse/Section6/RegionIIEpsilonPart1Proposition.lean)

    *Effect on the paper's results: none; this is the version used in the proof of Theorem 1.1.*

## Weak cosmic censorship for the circularly symmetric Einstein-scalar field system in 2+1 dimensions

### Errata

None.

### Deviations

The critical collapse paper uses two results from the companion paper, so this section has two entries.

#### Formulation of the statements

1. **Theorem 1.2 and §3, cited as Theorem 1.3 in the critical collapse paper.** Lean proves the mass gap for a maximal classical $C^2$ development of $C^3$ characteristic data on a finite cone. If the Hawking mass is below one at the cut, the development contains the full subtriangle up to that cut, including a cut at the cone's outer endpoint. This is the $k=2$ case of the companion argument, with $C^3$ data supplying the weighted $H^3$ regularity used there. The endpoint is the one needed in Proposition 6.1. Entry 17 explains how the constructed data give the subsequent classical $C^3$ continuation. [MassGapFiniteCone.lean](../CriticalCollapse/WCC2/MassGapFiniteCone.lean)

   *Effect on the paper's results: none; this is the version used in the proof of Theorem 1.1.*

2. **Theorem 1.1, Proposition 6.1 and §§6–7, cited in Theorem 1.2 and §7 of the critical collapse paper.** Lean applies the blueshift and trapping argument to finite partial data for the constructed background, using classical $C^3$ developments and the fixed exterior profile for $\lambda>0$. It establishes trapping near the first singular point and the finite-cone boundary conclusions for the positive branch. These are the conclusions used in Theorem 1.1. The companion paper's genericity theorem concerns the wider class of asymptotically AdS data. [BpRoot.lean](../CriticalCollapse/Section6/BpRoot.lean) · [MainTheoremDoubleNullCentre.lean](../CriticalCollapse/Main/MainTheoremDoubleNullCentre.lean)

   *Effect on the paper's results: none.*

There are no separate entries for proof steps or estimates given by reference in the companion paper.

## Outside scope

- Proposition 6.1 has no separate theorem statement in this record. Its mass-gap application and the continuation required by the negative branch enter the proof of Theorem 1.1.
- The geometric identification with maximal globally hyperbolic developments of the full Einstein–scalar system is a separate statement beyond the double-null quotient theorem recorded here. Likewise, the general asymptotically AdS weak cosmic censorship theorem and the all-$k$ mass-gap statement are outside the finite-cone applications verified here.
- The $(\lambda,n)=(0,4)$ correspondence with the numerical examples is a qualitative comparison. The analytic centre profile at $c^2=7/8$ is part of the Lean theorem. Numerical error estimates, conjectures, heuristics, and a systematic verification of the paper's remarks are outside scope.

Formalized by Serban Cicortas.
