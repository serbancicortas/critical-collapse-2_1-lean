module

public import CriticalCollapse.Proofs.RrChainD.ReviewedPropagation
public import CriticalCollapse.Proofs.BdFam.C2Regularity
public import CriticalCollapse.Proofs.BdFam.PrintedDifferences

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Gt36 BdFam

/-- Graph node RR-65-6, closed-chart calculus (BDFAM-CLOSE section 2.5):
the slice derivative of each actual Bondi family is its frozen partialV,
including at both endpoints. This uses C3 source regularity. -/
theorem rr656_kFamilySlice {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} {L u a b : ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D) (q : BdFam.KFamily) :
    ∀ x ∈ Icc a b, HasDerivWithinAt
      (fun y => q.value D O r phi (u, y))
      (partialV D (q.value D O r phi) (u, x)) (Icc a b) x := by
  intro x hx
  have hf := BdFam.Source.kFamily_regular hsol hv q
  exact (hf.differentiableOn one_ne_zero (u, x) (hDomain x hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x
    ((hasDerivWithinAt_const x (Icc a b) u).prodMk
      (hasDerivWithinAt_id x (Icc a b))) hDomain

/-- Graph node RR-65-6, actual-family propagation (BDFAM-CLOSE section
2.5). The complete six-row first-strip conclusion is an input, and all
eight k-families are propagated in their respective closed charts.
S2-K20 retains the sharp slope and both weaker consequences. This is
the analytic closed-chart step; the source-chart realization
and the two k-free predecessors are assembled separately. -/
theorem rr656_kFamilies_of_closedCharts
    {D De : Set (ℝ × ℝ)}
    {O r phi Oe re phie : ℝ × ℝ → ℝ}
    {L u V Ve v w U eps eta alpha C4 C6 kappa Q : ℝ}
    {I : Set ℝ} {S1 : Set (ℝ × ℝ)} {chart : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hsole : IsDoubleNullSolution 3 L De Oe re phie)
    (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hve : ∀ p ∈ De, 0 < partialV De re p)
    (hDomain : ∀ x ∈ Icc V 0, (u, x) ∈ D)
    (hDomaine : ∀ x ∈ Icc Ve 0, (u, x) ∈ De)
    (huI : u ∈ I) (hPair : (u, V) ∈ S1) (hChart : chart V = Ve)
    (hu : U = |u|) (hU : 0 < U) (hU1 : U ≤ 1)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hC4 : 0 ≤ C4) (hC6 : 0 ≤ C6) (hkappa : 0 ≤ kappa) (hQ : 0 ≤ Q)
    (hw : w ∈ Icc Ve 0) (hvb : v ∈ Icc V 0)
    (hwidth : |Ve| ≤ kappa * |V|)
    (hthin : Real.sqrt |V| ≤ eps)
    (hcompare : Real.sqrt |V| ≤ Q * |Ve| ^ ((1 : ℝ) / 2))
    (hS2K20 : ∀ t ∈ I,
      (∀ q : BdFam.KFamily,
        (∀ z ∈ Icc Ve 0, |partialV De (q.value De Oe re phie) (t, z)| ≤ C6 * |t| ^ (-12 : ℝ)) ∧
        (∀ z ∈ Icc V 0, |partialV D (q.value D O r phi) (t, z)| ≤ C6 * |t| ^ (-12 : ℝ))) ∧
      (∀ q : BdFam.KFamily,
        (∀ z ∈ Icc Ve 0, |partialV De (q.value De Oe re phie) (t, z)| ≤ C6 * |t| ^ (-20 : ℝ)) ∧
        (∀ z ∈ Icc V 0, |partialV D (q.value D O r phi) (t, z)| ≤ C6 * |t| ^ (-20 : ℝ))) ∧
      (∀ q : BdFam.KFamily,
        (∀ z ∈ Icc Ve 0, |partialV De (q.value De Oe re phie) (t, z)| ≤ C6 * |t| ^ (-100 : ℝ)) ∧
        (∀ z ∈ Icc V 0, |partialV D (q.value D O r phi) (t, z)| ≤ C6 * |t| ^ (-100 : ℝ))))
    (hRIIE1BD : ∀ t z, (t, z) ∈ S1 →
      (∀ i : Fin 3,
        |(BdBondi.radial De re)^[i.val] (bondiGamma De Oe re) (t, chart z) -
          (BdBondi.radial D r)^[i.val] (bondiGamma D O r) (t, z)| ≤
          C4 * eps * |t| ^ (-2 - (i.val : ℝ) - eta) + C4 * eps * |z| * |t| ^ (-10 : ℝ)) ∧
      |bondiGammabar De re (t, chart z) - bondiGammabar D r (t, z)| ≤ C4 * eps * |t| ^ (2 - eta) ∧
      (∀ j : Fin 2,
        |(BdBondi.radial De re)^[j.val + 1] (bondiGammabar De re) (t, chart z) -
          (BdBondi.radial D r)^[j.val + 1] (bondiGammabar D r) (t, z)| ≤
          C4 * eps * |t| ^ (-(j.val + 1 : ℝ) - eta) + C4 * eps * |z| * |t| ^ (-10 : ℝ)) ∧
      (∀ j : Fin 2,
        |(BdBondi.radial De re)^[j.val + 1] phie (t, chart z) -
          (1 - eps) * (BdBondi.radial D r)^[j.val + 1] phi (t, z)| ≤
          C4 * eps * |t| ^ (-(j.val + 1 : ℝ) - eta) + C4 * eps * |z| * |t| ^ (-10 : ℝ)) ∧
      |partialU De phie (t, chart z) - (1 - eps) * partialU D phi (t, z)| ≤
        C4 * eps * |t| ^ (1 - alpha - eta) ∧
      |BdBondi.radial De re (partialU De phie) (t, chart z) -
        (1 - eps) * BdBondi.radial D r (partialU D phi) (t, z)| ≤
        C4 * eps * |t| ^ (-2 - eta) + C4 * eps * |z| * |t| ^ (-10 : ℝ)) :
    ∀ q : BdFam.KFamily,
      |q.value De Oe re phie (u, w) - q.scale eps * q.value D O r phi (u, v)| ≤
        (C4 + (C4 + C6 * (kappa + 1)) * Q) * eps *
          (U ^ (-q.weight - eta) + |Ve| ^ ((1 : ℝ) / 2) * U ^ (-20 : ℝ)) := by
  intro q
  have hdata := (BdFam.Full.printedDifferences_iff.mp (hRIIE1BD u V hPair)).1 q
  rw [hChart, ← hu] at hdata
  apply rr656_reviewedPropagation hw hvb hU hU1 heps heps1 hC4 hC6 hkappa hQ
    (BdFam.scale_abs_le_one q heps heps1)
    (rr656_kFamilySlice hsole hve hDomaine q)
    (rr656_kFamilySlice hsol hv hDomain q)
  · simpa only [hu] using ((hS2K20 u huI).1 q).1
  · simpa only [hu] using ((hS2K20 u huI).1 q).2
  · nlinarith only [hdata]
  · exact hwidth
  · exact hthin
  · exact hcompare

end CriticalCollapse.RrChainD
