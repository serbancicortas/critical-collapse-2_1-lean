module

public import CriticalCollapse.Proofs.GAb1.Primitive

@[expose] public section

namespace CriticalCollapse.GAb1

open Real Set MeasureTheory intervalIntegral Filter Topology YClass
  Abel Abel2 Centre Flat Ab3H Ab3Full

/-- The regular kernel average in and L.159,
with k(x)=(1−x)^(-1/2). -/
noncomputable def kernelAverage (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f (τ*x) * (1-x) ^ (-(1/2 : ℝ))

/-- Graph node CTX-AB1: differentiation of the
regular kernel average for a C¹ datum, including the one-sided endpoints. -/
lemma ctxAb1_kernel_derivative {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ)) {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ) :
    HasDerivWithinAt (kernelAverage f)
      (correction (derivWithin f (Icc 0 ℓ)) τ) (Icc 0 ℓ) τ := by
  let q := derivWithin f (Icc 0 ℓ)
  let fe := c1Extend ℓ f q
  let qe : ℝ → ℝ := fun y => q (projIcc 0 ℓ hℓ.le y)
  have hqc : ContinuousOn q (Icc 0 ℓ) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl
  have hqec : Continuous qe := hqc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun y => (projIcc 0 ℓ hℓ.le y).2)
  have hfd : ∀ y, HasDerivAt fe (qe y) y :=
    hasDerivAt_c1Extend hℓ (fun y hy =>
      ((hf.differentiableOn (by norm_num)) y hy).hasDerivWithinAt)
  have he : EqOn (kernelAverage fe) (kernelAverage f) (Icc 0 ℓ) := by
    intro t ht
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only [fe]
    rw [c1Extend_eq (mul_mem ht (by rwa [uIcc_of_le zero_le_one] at hx))]
  have heq : (∫ x in (0 : ℝ)..1, x * qe (τ*x) * (1-x) ^ (-(1/2 : ℝ))) =
      correction q τ := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only [qe]
    rw [projIcc_of_mem hℓ.le (mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx))]
  rw [← heq]
  exact (hasDerivAt_kernelIntegral hfd hqec τ).hasDerivWithinAt.congr
    (fun t ht => (he ht).symm) (he hτ).symm

/-- Graph node CTX-AB1: integration by parts
rewrites A⁻¹f as the derivative of A⁻¹ of a primitive minus half a regular
kernel average. This identity is valid for every C¹ datum. -/
lemma ctxAb1_primitive_identity {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ))
    (hg : ContDiffOn ℝ 2 g (Icc 0 ℓ))
    (he : EqOn (derivWithin g (Icc 0 ℓ)) f (Icc 0 ℓ))
    (he2 : EqOn (iteratedDerivWithin 2 g (Icc 0 ℓ))
      (derivWithin f (Icc 0 ℓ)) (Icc 0 ℓ)) {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ) :
    abelInverse ℓ f τ = derivWithin (abelInverse ℓ g) (Icc 0 ℓ) τ -
      (1/2) * kernelAverage f τ := by
  let q := derivWithin f (Icc 0 ℓ)
  let fe := c1Extend ℓ f q
  let qe : ℝ → ℝ := fun y => q (projIcc 0 ℓ hℓ.le y)
  have hqc : ContinuousOn q (Icc 0 ℓ) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl
  have hqec : Continuous qe := hqc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun y => (projIcc 0 ℓ hℓ.le y).2)
  have hfd : ∀ y, HasDerivAt fe (qe y) y :=
    hasDerivAt_c1Extend hℓ (fun y hy =>
      ((hf.differentiableOn (by norm_num)) y hy).hasDerivWithinAt)
  have hibp := ibp_psi hfd hqec τ
  have hfc : ContinuousOn (fun x => f (τ*x)) (uIcc (0 : ℝ) 1) :=
    hf.continuousOn.comp (by fun_prop)
      (fun x hx => mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx))
  have hqc' : ContinuousOn (fun x => q (τ*x)) (uIcc (0 : ℝ) 1) :=
    hqc.comp (by fun_prop)
      (fun x hx => mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx))
  have hiq : IntervalIntegrable (fun x => q (τ*x) * (1-x) ^ (-(1/2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.continuousOn_mul hqc'
  have hixq : IntervalIntegrable (fun x => x * q (τ*x) * (1-x) ^ (-(1/2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.continuousOn_mul (continuousOn_id.mul hqc')
  have hif : IntervalIntegrable (fun x => f (τ*x) * (1-x) ^ (-(1/2 : ℝ))) volume 0 1 :=
    intervalIntegrable_one_sub_rpow.continuousOn_mul hfc
  have hint : (∫ x in (0 : ℝ)..1, τ * qe (τ*x) * (1-x) ^ (1/2 : ℝ) -
      (1/2) * (fe (τ*x) * (1-x) ^ (-(1/2 : ℝ)))) =
      τ * (∫ x in (0 : ℝ)..1, q (τ*x) * (1-x) ^ (-(1/2 : ℝ))) -
      τ * correction q τ - (1/2) * kernelAverage f τ := by
    unfold correction kernelAverage
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hiq.const_mul τ) (hixq.const_mul τ),
      ← intervalIntegral.integral_sub ((hiq.const_mul τ).sub (hixq.const_mul τ)) (hif.const_mul (1/2))]
    apply intervalIntegral.integral_congr
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at hx
    have hm := mul_mem hτ hxI
    have hp : (1-x) ^ (1/2 : ℝ) = (1-x) * (1-x) ^ (-(1/2 : ℝ)) := by
      rcases hxI.2.lt_or_eq with hx1 | hx1
      · have h := Real.rpow_add (by linarith : 0 < 1-x) 1 (-(1/2 : ℝ))
        rw [Real.rpow_one] at h
        rw [← h]; norm_num
      · subst x; norm_num
    dsimp only [qe, fe]
    rw [projIcc_of_mem hℓ.le hm, c1Extend_eq hm, hp]
    ring
  rw [hint] at hibp
  have hfe0 : fe 0 = f 0 := c1Extend_eq ⟨le_rfl, hℓ.le⟩
  rw [hfe0] at hibp
  have hdg := ((gtCtAb2_supBound_C1 hℓ hℓ1 hg).1 τ hτ).derivWithin
    ((uniqueDiffOn_Icc hℓ) τ hτ)
  have hi1 : (∫ x in (0 : ℝ)..1, derivWithin g (Icc 0 ℓ) (τ*x) *
      (1-x) ^ (-(1/2 : ℝ))) = kernelAverage f τ := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [he (mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx))]
  have hi2 : (∫ x in (0 : ℝ)..1, x * derivWithin (derivWithin g (Icc 0 ℓ))
      (Icc 0 ℓ) (τ*x) * (1-x) ^ (-(1/2 : ℝ))) = correction q τ := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hD : derivWithin (derivWithin g (Icc 0 ℓ)) (Icc 0 ℓ) =
        iteratedDerivWithin 2 g (Icc 0 ℓ) := by
      funext z
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [hD]
    dsimp only
    rw [he2 (mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx))]
  rw [hdg, hi1, hi2]
  unfold abelInverse
  change f 0 + τ * (∫ x in (0 : ℝ)..1, q (τ*x) * (1-x) ^ (-(1/2 : ℝ))) = _
  linarith

/-- Graph node CTX-AB1: for weighted
Y¹ data the inverse is C¹ on the closed interval, with derivative M₁[f′]
and the required vertex value 2f′(0). No unweighted Hölder assumption is added. -/
theorem ctxAb1_C1 {α ℓ : ℝ} (hα : 1/2 < α ∧ α < 1) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) {f : ℝ → ℝ} (hf : MemY1 α ℓ f) :
    ContDiffOn ℝ 1 (abelInverse ℓ f) (Icc 0 ℓ) ∧
    (∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt (abelInverse ℓ f)
      (abelM1 (derivWithin f (Icc 0 ℓ)) τ) (Icc 0 ℓ) τ) ∧
    (∀ τ ∈ Icc 0 ℓ, derivWithin (abelInverse ℓ f) (Icc 0 ℓ) τ =
      abelM1 (derivWithin f (Icc 0 ℓ)) τ) ∧
    derivWithin (abelInverse ℓ f) (Icc 0 ℓ) 0 = 2 * derivWithin f (Icc 0 ℓ) 0 := by
  obtain ⟨g, hg, he, he2, hs⟩ := ctxAb1_primitive hℓ hf
  have hG := gtCtAb2_C2 hα hℓ hℓ1 hg
  have hU := uniqueDiffOn_Icc hℓ
  have hId : ∀ τ ∈ Icc 0 ℓ, abelInverse ℓ f τ =
      derivWithin (abelInverse ℓ g) (Icc 0 ℓ) τ - (1/2) * kernelAverage f τ :=
    fun τ hτ => ctxAb1_primitive_identity hℓ hℓ1 hf.1 hg.1 he he2 hτ
  have hder : ∀ τ ∈ Icc 0 ℓ, HasDerivWithinAt (abelInverse ℓ f)
      (abelM1 (derivWithin f (Icc 0 ℓ)) τ) (Icc 0 ℓ) τ := by
    intro τ hτ
    have hGD : ContDiffOn ℝ 1 (derivWithin (abelInverse ℓ g) (Icc 0 ℓ)) (Icc 0 ℓ) :=
      hG.1.derivWithin hU (by norm_num)
    have hgd := hGD.differentiableOn (by norm_num) τ hτ
    have hgd' : HasDerivWithinAt (derivWithin (abelInverse ℓ g) (Icc 0 ℓ))
        (gtCtAb2M (iteratedDerivWithin 2 g (Icc 0 ℓ)) τ) (Icc 0 ℓ) τ := by
      have hd := hgd.hasDerivWithinAt
      have heD : derivWithin (derivWithin (abelInverse ℓ g) (Icc 0 ℓ)) (Icc 0 ℓ) τ =
          iteratedDerivWithin 2 (abelInverse ℓ g) (Icc 0 ℓ) τ := by
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rwa [heD, hG.2.1 τ hτ] at hd
    have hd := hgd'.sub ((ctxAb1_kernel_derivative hℓ hf.1 hτ).const_mul (1/2))
    have hcorr : correction (iteratedDerivWithin 2 g (Icc 0 ℓ)) τ =
        correction (derivWithin f (Icc 0 ℓ)) τ := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [he2 (mul_mem hτ (by rwa [uIcc_of_le zero_le_one] at hx))]
    have hM := M1_eq_M_sub hα hℓ hℓ1 hg hτ
    rw [M1_congr he2 hτ, hcorr] at hM
    rw [← hM] at hd
    exact hd.congr (fun t ht => hId t ht) (hId τ hτ)
  have hde := fun τ hτ => (hder τ hτ).derivWithin (hU τ hτ)
  refine ⟨?_, hder, hde, ?_⟩
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun τ hτ => (hder τ hτ).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (ctxAb1_M1_continuous hα hℓ hℓ1 hf).1.congr hde
  · rw [hde 0 ⟨le_rfl, hℓ.le⟩, gtCtAb3_M1_zero]

end CriticalCollapse.GAb1
