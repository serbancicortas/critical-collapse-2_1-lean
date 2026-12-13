module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
public import CriticalCollapse.Proofs.RrChainD.StandingWholeConeMixed
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity
public import CriticalCollapse.Proofs.NonColl.CentreNormalization
public import CriticalCollapse.Proofs.NonColl.PhysicalLowerCharts
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem Geom LocRi191 NCData RiiX2 GammaCe B0

set_option autoImplicit false

/-- Outgoing radius slope stays positive along the backward development.
Each incoming segment ends on the terminal cone or on the normalized centre. -/
theorem regionIIEpsilonPart2_nativeSlope {Λ a t X : ℝ} {f : ℝ → ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ} (hΛ : Λ < 0)
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine f Ωd rd φd)
    (hSlope : ∀ v ∈ Icc t X, 0 < partialV d.domain d.radius (t,v)) :
    ∀ p ∈ d.domain, 0 < partialV d.domain d.radius p := by
  intro p hp
  obtain ⟨ha, hut, huv, hvX⟩ := d.sub hp
  let b := min t p.2
  have hpb : p.1 ≤ b := le_min hut huv
  have hSeg (u : ℝ) (hu : u ∈ Icc p.1 b) : (u, p.2) ∈ d.domain := by
    have hK : (u,p.2) ∈ kM a t X :=
      ⟨ha.trans hu.1, hu.2.trans (min_le_left _ _), hu.2.trans (min_le_right _ _), hvX⟩
    exact d.past.2 p hp (u,p.2) hK ⟨hu.1,le_rfl⟩
  have hAtB : 0 < partialV d.domain d.radius (b,p.2) := by
    rcases le_total t p.2 with h | h
    · rw [show b = t from min_eq_left h]
      exact hSlope p.2 ⟨h, hvX⟩
    · have hCentre : (b,p.2) ∈ centerLine := min_eq_right h
      rw [(d.centre _ ⟨hSeg b ⟨hpb,le_rfl⟩,hCentre⟩).2.1]
      norm_num
  have hMixed (u : ℝ) (hu : u ∈ Icc p.1 b) :
      partialU d.domain (partialV d.domain d.radius) (u,p.2) ≤ 0 := by
    have hq := hSeg u hu
    have hR : 0 ≤ d.radius (u,p.2) := by
      by_cases hcent : (u,p.2) ∈ centerLine
      · rw [(d.centre _ ⟨hq,hcent⟩).1]
      · exact (d.positive _ hq hcent).le
    have hProd := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hΛ.le (d.solution.2.2.2.2.2.1 _ hq).le) hR
    linarith only [(d.solution.2.2.2.2.2.2 _ hq).2.1, hProd]
  have hNonneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
    (f := fun u => -partialU d.domain (partialV d.domain d.radius) (u,p.2))
    hpb (fun u hu => neg_nonneg.mpr (hMixed u hu))
  rw [intervalIntegral.integral_neg] at hNonneg
  have hNonpos := neg_nonneg.mp hNonneg
  have hRadius₂ : ContDiffOn ℝ 2 d.radius d.domain := d.solution.2.2.2.1.of_le (by norm_num)
  rw [Energy2.integral_partialU_segment d.solution.2.1
    (DoubleNull.contDiffOn_partialV hRadius₂ d.solution.2.1)
    (fun u hu => hSeg u (by rwa [uIcc_of_le hpb] at hu))] at hNonpos
  exact hAtB.trans_le (sub_nonpos.mp hNonpos)

/-- Restrict the common development to the two frozen lower regions, and
apply the real-index power chart on the first strip. The centre and
terminal data are preserved in the original chart. -/
theorem regionIIEpsilonPart2_lowerCharts
    {Λ c a ε X : ℝ} (hat : a < uEpsVal ε) (ht : uEpsVal ε < 0)
    (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hsubcrit : (cEps c ε) ^ 2 < 1)
    (hSmall : |a| < (curveCoeffEps c Λ ε) ^ (-(1 / ((cEps c ε) ^ 2 + 1))))
    (hX : vCurve ((1 - ε) * c) Λ (uEpsVal ε) ≤ X)
    {Ωd rd φd r φ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a (uEpsVal ε) X) (dataM a (uEpsVal ε) X)
      centerLine (phiCenterLog ((1 - ε) * c)) Ωd rd φd)
    (hCorner : (a, vCurve ((1 - ε) * c) Λ (uEpsVal ε)) ∈ d.domain)
    (hSlope : ∀ v ∈ Icc (uEpsVal ε) X,
      0 < partialV d.domain d.radius (uEpsVal ε, v))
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
    rw [hCurve]
    exact fun p hp => d.past.2 _ hCorner p
      ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hX⟩ ⟨hp.1, hp.2.2.2⟩
  have hSlope' := regionIIEpsilonPart2_nativeSlope hΛ d hSlope
  have hCentre := NonColl.nonCollapsingDataDefinition_centerNormalization hat
    (fun x hx => by
      unfold phiCenterLog
      exact (differentiableAt_id.neg.log (neg_pos.mpr (hx.2.trans_lt ht)).ne').const_mul _) d
  obtain ⟨hD, hSol, hData, hPos, hSolV, hFields, hPosV⟩ :=
    NonColl.mainNoncollapsingProposition_physicalLowerCharts hat ht hΛ hc hsubcrit hSmall
      d.solution hCentre hCover hSlope'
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

/-- The corrected frozen owner and the audited comparison contracts use
the same physical first strip, including both boundary rays. -/
theorem regionIIEpsilonPart2_firstStrip_eq (c Λ uIn ε : ℝ) :
    regionIIEpsS1Set c Λ uIn ε = RrChainC.firstStrip c Λ uIn ε := by
  ext p
  simp only [regionIIEpsS1Set, RrChainC.firstStrip, NCData.regionIIEps,
    Rrx294.epsilonSeam, Eps290.vCurveEps_eq_vCurve, uEpsVal, Elem.uEps,
    mem_ofPred_eq, and_assoc, cEps]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,h₂,h₃,h₄.trans (neg_nonpos.mpr (by positivity)),h₄⟩
  · rintro ⟨h₁,h₂,h₃,_,h₄⟩
    exact ⟨h₁,h₂,h₃,h₄⟩

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_lowerCharts
