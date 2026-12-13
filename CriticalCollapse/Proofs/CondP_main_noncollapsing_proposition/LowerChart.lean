module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.NonColl.CentreNormalization
public import CriticalCollapse.Proofs.NonColl.PhysicalLowerCharts
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem Geom LocRi191 NCData RiiX2

set_option autoImplicit false

/-- Restrict the common development to the two frozen lower regions, and
apply the real-index power chart on the first strip. The centre and
terminal data are preserved in the original chart. -/
theorem mainNoncollapsing_lowerCharts
    {Λ c a ε X : ℝ} (hat : a < uEpsVal ε) (ht : uEpsVal ε < 0)
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hsubcrit : (cEps c ε) ^ 2 < 1)
    (hSmall : |a| < (curveCoeffEps c Λ ε) ^ (-(1 / ((cEps c ε) ^ 2 + 1))))
    (hX : vCurve ((1 - ε) * c) Λ (uEpsVal ε) ≤ X)
    {Ωd rd φd r φ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a (uEpsVal ε) X) (dataM a (uEpsVal ε) X)
      centerLine (phiCenterLog ((1 - ε) * c)) Ωd rd φd)
    (hDomain : d.domain = kM a (uEpsVal ε) X)
    (hSlope : ∀ p ∈ d.domain, 0 < partialV d.domain d.radius p)
    (hTrace : ∀ w ∈ Icc (uEpsVal ε) (vCurve ((1 - ε) * c) Λ (uEpsVal ε)),
      d.radius (uEpsVal ε, w) = r (uEpsVal ε, w) ∧
      d.scalar (uEpsVal ε, w) = (1 - ε) * φ (uEpsVal ε, w)) :
    let S₁ := regionIIEpsS1Set c Λ a ε
    let D₁ := regionIEpsSet c Λ a ε ∪ S₁
    let m := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
    let F := coordVEpsMap c ε
    let S₁V := (fun p : ℝ × ℝ => (p.1, F p.2)) '' S₁
    let ΩV := fun p : ℝ × ℝ =>
      d.lapse (p.1, inverseVChart m p.2) * derivWithin (inverseVChart m) (Iio 0) p.2
    let rV := fun p : ℝ × ℝ => d.radius (p.1, inverseVChart m p.2)
    let φV := fun p : ℝ × ℝ => d.scalar (p.1, inverseVChart m p.2)
    D₁ = kM a (uEpsVal ε) (vCurve ((1 - ε) * c) Λ (uEpsVal ε)) ∧
    IsDoubleNullSolution 3 Λ D₁ d.lapse d.radius d.scalar ∧
    HasCenterData D₁ (phiCenterLog ((1 - ε) * c)) d.lapse d.radius d.scalar ∧
    (∀ w, (uEpsVal ε, w) ∈ D₁ → d.radius (uEpsVal ε, w) = r (uEpsVal ε, w) ∧
      d.scalar (uEpsVal ε, w) = (1 - ε) * φ (uEpsVal ε, w)) ∧
    (∀ p ∈ D₁, 0 < partialV D₁ d.radius p) ∧
    IsDoubleNullSolution 3 Λ S₁V ΩV rV φV ∧
    (∀ p ∈ S₁, rV (p.1, F p.2) = d.radius p ∧ φV (p.1, F p.2) = d.scalar p ∧
      ΩV (p.1, F p.2) = 2 * m * |F p.2| ^ (2 * m - 1) * d.lapse p) ∧
    ∀ p ∈ S₁V, 0 < rV p ∧ 0 < partialV S₁V rV p := by
  intro S₁ D₁ m F S₁V ΩV rV φV
  have hCurve (u : ℝ) : vCurveEps c Λ ε u = vCurve ((1 - ε) * c) Λ u :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
  have hCover : kM a (uEpsVal ε) (vCurveEps c Λ ε (uEpsVal ε)) ⊆ d.domain := by
    rw [hCurve, hDomain]
    exact fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hX⟩
  have hCentre := NonColl.nonCollapsingDataDefinition_centerNormalization hat
    (fun x hx => by
      unfold phiCenterLog
      exact (differentiableAt_id.neg.log (neg_pos.mpr (hx.2.trans_lt ht)).ne').const_mul _) d
  obtain ⟨hD, hSol, hData, hPos, hSolV, hFields, hPosV⟩ :=
    NonColl.mainNoncollapsingProposition_physicalLowerCharts hat ht hΛ hc hsubcrit hSmall
      d.solution hCentre hCover hSlope
  have hS : {p : ℝ × ℝ | p.1 ∈ Icc a (uEpsVal ε) ∧
      p.2 ∈ Icc (vCurveEps c Λ ε p.1) (vCurveEps c Λ ε (uEpsVal ε))} = S₁ := by
    simp only [S₁, regionIIEpsS1Set, mem_Icc, hCurve, and_assoc]
  have hI : regionIEps a (uEpsVal ε) c Λ ε = regionIEpsSet c Λ a ε := by
    simp only [regionIEps, regionIEpsSet, hCurve]
  rw [hS] at hD hSol hData hPos hSolV hFields hPosV
  simp only [hI, hCurve] at hD hSol hData hPos hSolV hFields hPosV
  have hD' : D₁ = kM a (uEpsVal ε) (vCurve ((1 - ε) * c) Λ (uEpsVal ε)) := hD
  refine ⟨hD', hSol, hData, ?_, hPos, hSolV, ?_, hPosV⟩
  · intro w hw
    rw [hD'] at hw
    exact hTrace w hw.2.2
  · intro p hp
    obtain ⟨hΩ, hr, hφ⟩ := hFields p hp
    exact ⟨hr, hφ, hΩ⟩

end CriticalCollapse.Cond
