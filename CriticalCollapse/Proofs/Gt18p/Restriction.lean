module

public import CriticalCollapse.Proofs.Gt18p.GeometryBootstrap
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.BPIds2.Geometry

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/-- Graph node GT-18p#delta-geometry-log-estimates:
restriction to a smaller centre triangle retains the full frozen solution, regular-centre
conditions and all three cone traces, including the new one-sided top corner. -/
theorem CentreComparison.restrict {Λ a d : ℝ} (ha : 0 < a) (had : a ≤ d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    CentreComparison Λ a Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ := by
  let D := CentreExt.centreTriangle 0 d
  let Q := CentreExt.centreTriangle 0 a
  have hsub : Q ⊆ D := by intro p hp; exact ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hQu := CentreExt.uniqueDiffOn_centreTriangle ha
  have hleft := Model2.isDoubleNullSolution_mono h.left hsub hQu
  have hright := Model2.isDoubleNullSolution_mono h.right hsub hQu
  have hseg : BPIds2.HasCentreSegments Q := by
    simpa only [univ_inter] using BPIds2.gt04_segments_inter_centreTriangle ha (U := univ) isOpen_univ
  have hrc : ∀ {Ω r φ : ℝ × ℝ → ℝ}, IsDoubleNullSolution 2 Λ Q Ω r φ →
      BPIds2.RegularCentre Λ D Ω r φ → BPIds2.RegularCentre Λ Q Ω r φ := by
    intro Ω r φ hsol hr
    refine ⟨hQu, hsol.2.2.2.1.of_le (by norm_num), hsol.2.2.1.of_le (by norm_num),
      hsol.2.2.2.2.1.of_le (by norm_num), hsol.2.2.2.2.2.1,
      (fun _ hp => hp.2.1), (fun p hp => hr.radiusNonneg p (hsub hp)), hseg,
      (fun t ht => hr.radiusZero t (hsub ht)), ?_,
      (fun p hp => (hsol.2.2.2.2.2.2 p hp).1),
      (fun p hp => (hsol.2.2.2.2.2.2 p hp).2.1)⟩
    intro t ht
    have hdif := hr.radiusRegular.differentiableOn (by norm_num) (t, t) (hsub ht)
    have heU := Model2.partialU_subset hsub hQu ht hdif
    have heV := Model2.partialV_subset hsub hQu ht hdif
    simpa only [hawkingMass, heU, heV] using hr.massZero t (hsub ht)
  exact ⟨hleft, hright, hrc hleft h.regular_left, hrc hright h.regular_right,
    (fun p hp => h.radius_left_positive p (hsub hp)),
    (fun p hp => h.radius_right_positive p (hsub hp)),
    (fun t ht => h.same_radius t ⟨ht.1, ht.2.trans had⟩),
    (fun t ht => h.same_logLapse t ⟨ht.1, ht.2.trans had⟩),
    (fun t ht => h.same_scalar t ⟨ht.1, ht.2.trans had⟩)⟩

/-- Graph node GT-18p#delta-geometry-log-estimates:
the scalar bulk on a restricted triangle is exactly the bulk using the ambient
within-domain derivatives. This is the derivative convention needed for uniform local constants. -/
theorem scalarBulk_restrict {Λ a d s : ℝ} (ha : 0 < a) (had : a ≤ d)
    (hs : s ∈ Icc 0 a) {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    scalarBulk (CentreExt.centreTriangle 0 a) r₁ (delta φ₁ φ₂) s a =
      scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s a := by
  have hsub : CentreExt.centreTriangle 0 a ⊆ CentreExt.centreTriangle 0 d := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hψ : ContDiffOn ℝ 2 (delta φ₁ φ₂) (CentreExt.centreTriangle 0 d) :=
    h.left.2.2.2.2.1.sub h.right.2.2.2.2.1
  unfold scalarBulk
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hs.1] at hu
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le (hu.2.trans hs.2)] at hv
  have hp : (u, v) ∈ CentreExt.centreTriangle 0 a := ⟨hu.1, hv.1, hv.2⟩
  have hdif := hψ.differentiableOn (by norm_num) (u, v) (hsub hp)
  have hu' := Model2.partialU_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hp hdif
  have hv' := Model2.partialV_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hp hdif
  change r₁ (u, v) * (partialU (CentreExt.centreTriangle 0 a) (delta φ₁ φ₂) (u, v) ^ 2 +
    partialV (CentreExt.centreTriangle 0 a) (delta φ₁ φ₂) (u, v) ^ 2) = _
  rw [hu', hv']

/-- Graph node GT-18p#delta-geometry-log-estimates:
the full geometric norm on a smaller triangle agrees with the ambient-derivative
norm, including the new closed boundary and centre. -/
theorem geometryMax_restrict {Λ a d s : ℝ} (ha : 0 < a) (had : a ≤ d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    geometryMax (CentreExt.centreTriangle 0 a) Ω₁ Ω₂ r₁ r₂ s a =
      geometryMax (CentreExt.centreTriangle 0 d) Ω₁ Ω₂ r₁ r₂ s a := by
  have hsub : CentreExt.centreTriangle 0 a ⊆ CentreExt.centreTriangle 0 d := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans had⟩
  have hr : ContDiffOn ℝ 2 (delta r₁ r₂) (CentreExt.centreTriangle 0 d) :=
    (h.left.2.2.2.1.of_le (by norm_num)).sub (h.right.2.2.2.1.of_le (by norm_num))
  unfold geometryMax
  apply congrArg sSup
  apply image_congr
  intro p hp
  have hpQ := pastTriangle_subset s a hp
  have hdif := hr.differentiableOn (by norm_num) p (hsub hpQ)
  rw [Model2.partialV_subset hsub (CentreExt.uniqueDiffOn_centreTriangle ha) hpQ hdif]

end Gt18p
end CriticalCollapse
