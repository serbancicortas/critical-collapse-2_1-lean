module

public import CriticalCollapse.Proofs.Prio12.FirstStripTraceExtension
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set MeasureTheory Filter
open scoped Topology

private theorem boundedSmoothExtension {a b M : ℝ} (hab : a < b) (hb : b < 0)
    (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hbound : ∀ x ∈ Icc a b, |f x| ≤ M) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Ico a 0) ∧ EqOn g f (Icc a b) ∧
      ∀ x : ℝ, |g x| ≤ 2*(M+1) := by
  obtain ⟨F,hF,hEq⟩ := Prio12.rr64A_extendTraceC1 hab hb hf
  let k := M+1
  let χ := fun x : ℝ => x * Real.smoothTransition (2-(x/k)^2)
  have hk : 0 < k := by dsimp [k]; linarith
  have hχ : ContDiff ℝ 1 χ :=
    contDiff_id.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_id.div_const k).pow 2)))
  refine ⟨χ ∘ F,hχ.comp_contDiffOn hF,?_,?_⟩
  · intro x hx
    have h := hbound x hx
    change χ (F x) = f x
    rw [hEq hx]
    have hq : |f x/k| ≤ 1 := by
      rw [abs_div,abs_of_pos hk]
      exact (div_le_one hk).mpr (h.trans (by dsimp [k]; linarith))
    have hs : (f x/k)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg (f x/k)) zero_le_one).mpr hq
    dsimp [χ]
    rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  · intro x
    change |χ (F x)| ≤ 2*k
    dsimp [χ]
    by_cases h : |F x| ≤ 2*k
    · rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h
    · have hq : 2 ≤ |F x/k| := by
        rw [abs_div,abs_of_pos hk]
        exact (le_div_iff₀ hk).mpr (le_of_lt (lt_of_not_ge h))
      have hs : 4 ≤ (F x/k)^2 := by
        simpa only [sq_abs, show (2:ℝ)^2 = 4 by norm_num] using (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg (F x/k))).mpr hq
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero,abs_zero]
      positivity

/-- RR64B-CLOSE §3.1, finite matching data for the approximate scalar.
A weighted theta trace on a closed negative interval has a C¹ extension
with a coefficient depending only on the original coefficient. -/
theorem rr64b1_extendWeightedTheta {a b M : ℝ} (hab : a < b) (hb : b < 0)
    (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hbound : ∀ x ∈ Icc a b, |f x| ≤ M*|x|^(-(1/2):ℝ)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Ico a 0) ∧ EqOn g f (Icc a b) ∧
      ∀ x ∈ Ico a 0, |g x| ≤ (2*(M+1))*|x|^(-(1/2):ℝ) := by
  have hPow (s : Set ℝ) (hs : ∀ x ∈ s, x < 0) (e : ℝ) :
      ContDiffOn ℝ 1 (fun x : ℝ => (-x)^e) s :=
    contDiffOn_id.neg.rpow_const_of_ne (fun x hx => (neg_pos.mpr (hs x hx)).ne')
  have hneg (x : ℝ) (hx : x ∈ Icc a b) : x < 0 := hx.2.trans_lt hb
  have hcancel {x : ℝ} (hx : x < 0) : |x|^(1/2:ℝ)*|x|^(-(1/2):ℝ) = 1 := by
    rw [← Real.rpow_add (abs_pos.mpr hx.ne)]
    norm_num
  obtain ⟨F,hF,hEq,hFbound⟩ := boundedSmoothExtension hab hb hM
    (hf.mul (hPow (Icc a b) hneg (1/2))) (by
      intro x hx
      have hx₀ := hneg x hx
      rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx₀.le) _),← abs_of_neg hx₀]
      calc
        _ ≤ (M*|x|^(-(1/2):ℝ))*|x|^(1/2:ℝ) :=
          mul_le_mul_of_nonneg_right (hbound x hx) (by positivity)
        _ = M := by rw [mul_assoc,mul_comm (|x|^(-(1/2):ℝ)),hcancel hx₀,mul_one])
  refine ⟨fun x => F x*(-x)^(-(1/2):ℝ),hF.mul (hPow _ (fun _ hx => hx.2) _),?_,?_⟩
  · intro x hx
    change F x*(-x)^(-(1/2):ℝ) = f x
    rw [hEq hx]
    change f x*(-x)^(1/2:ℝ)*(-x)^(-(1/2):ℝ) = f x
    rw [← abs_of_neg (hneg x hx),mul_assoc,hcancel (hneg x hx),mul_one]
  · intro x hx
    change |F x*(-x)^(-(1/2):ℝ)| ≤ _
    rw [← abs_of_neg hx.2,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (hFbound x) (by positivity)

private theorem primitive_hasDerivWithinAt {a x : ℝ} {F : ℝ → ℝ}
    (hx : x ∈ Ico a 0) (hF : ContinuousOn F (Ico a 0)) :
    HasDerivWithinAt (fun y => ∫ t in a..y, F t) (F x) (Ico a 0) x := by
  let b := x/2
  have hxb : x < b := by dsimp [b]; linarith [hx.2]
  have hb : b < 0 := by dsimp [b]; linarith [hx.2]
  have hs : Icc a b ⊆ Ico a 0 := fun _ hy => ⟨hy.1,hy.2.trans_lt hb⟩
  have hmem : Icc a b ∈ 𝓝[Ico a 0] x := by
    rw [mem_nhdsWithin]
    exact ⟨Iio b,isOpen_Iio,hxb,fun y hy => ⟨hy.2.1,hy.1.le⟩⟩
  have hint := (hF.mono (show Icc a x ⊆ Ico a 0 from
    fun _ hy => ⟨hy.1,hy.2.trans_lt hx.2⟩)).intervalIntegrable_of_Icc (μ := volume) hx.1
  have hFc := hF.mono hs
  let : Fact (x ∈ Icc a b) := ⟨⟨hx.1,hxb.le⟩⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) (t := Icc a b)
    hint (hFc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    (hFc x ⟨hx.1,hxb.le⟩)).mono_of_mem_nhdsWithin hmem

/-- RR64B-CLOSE §3.1, finite matching data for the approximate scalar.
Extend the weighted tangential derivative and integrate it to preserve
the original scalar values on the finite matching interval. -/
theorem rr64b1_extendWeightedScalar {a b M : ℝ} (hab : a < b) (hb : b < 0)
    (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hbound : ∀ x ∈ Icc a b, |derivWithin f (Icc a b) x| ≤ M*|x|⁻¹) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Ico a 0) ∧ EqOn g f (Icc a b) ∧
      ∀ x ∈ Ico a 0, |derivWithin g (Ico a 0) x| ≤ (2*(M+1))*|x|⁻¹ := by
  let D := derivWithin f (Icc a b)
  have hD : ContDiffOn ℝ 1 D (Icc a b) :=
    (hf.fderivWithin (uniqueDiffOn_Icc hab) (by norm_num)).clm_apply contDiffOn_const
  obtain ⟨G,hG,hEq,hGbound⟩ := boundedSmoothExtension hab hb hM (hD.mul contDiffOn_id.neg) (by
    intro x hx
    rw [abs_mul,abs_neg]
    calc
      _ ≤ (M*|x|⁻¹)*|x| := mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
      _ = M := by rw [mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr (hx.2.trans_lt hb).ne),mul_one])
  let P := fun x : ℝ => G x / (-x)
  have hP : ContDiffOn ℝ 1 P (Ico a 0) :=
    hG.div contDiffOn_id.neg (fun x hx => (neg_pos.mpr hx.2).ne')
  have hPD : EqOn P D (Icc a b) := by
    intro x hx
    change G x / (-x) = D x
    rw [hEq hx]
    exact mul_div_cancel_right₀ _ (neg_pos.mpr (hx.2.trans_lt hb)).ne'
  let g := fun x => f a + ∫ t in a..x, P t
  have hg (x : ℝ) (hx : x ∈ Ico a 0) : HasDerivWithinAt g (P x) (Ico a 0) x :=
    (primitive_hasDerivWithinAt hx hP.continuousOn).const_add (f a)
  have hder := fun x hx => (hg x hx).derivWithin (uniqueDiffOn_Ico a 0 x hx)
  refine ⟨g,?_,?_,?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ico a 0)]
    exact ⟨fun x hx => (hg x hx).differentiableWithinAt,by simp,hP.congr hder⟩
  · intro x hx
    have hsub : Icc a x ⊆ Icc a b := fun _ hy => ⟨hy.1,hy.2.trans hx.2⟩
    have hI : IntervalIntegrable D volume a x := (hD.continuousOn.mono hsub).intervalIntegrable_of_Icc hx.1
    have hInt := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
      (hf.continuousOn.mono hsub) (f' := D) (by
        intro y hy
        have hy' : y ∈ Icc a b := hsub (Ioo_subset_Icc_self hy)
        have h := ((hf.differentiableOn (by norm_num)) y hy').hasDerivWithinAt
        apply h.mono_of_mem_nhdsWithin
        rw [mem_nhdsWithin]
        exact ⟨Iio b,isOpen_Iio,hy.2.trans_le hx.2,
          fun z hz => ⟨hy.1.le.trans hz.2.le,hz.1.le⟩⟩) hI
    change f a + (∫ t in a..x, P t) = f x
    rw [intervalIntegral.integral_congr (g := D) (by
      intro y hy
      rw [uIcc_of_le hx.1] at hy
      exact hPD (hsub hy)),hInt]
    ring
  · intro x hx
    rw [hder x hx]
    change |G x / (-x)| ≤ _
    rw [abs_div,abs_neg,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hGbound x) (by positivity)

end CriticalCollapse.RrChainD
