module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RadialEstimates

@[expose] public section
namespace CriticalCollapse.Cond

open Set

/-- Extend the comparison across an adjacent closed interval using only
the second radial derivative difference there. The lower orders start at
the common seam, where both within-jets agree with the whole-cone jets. -/
theorem COV_NEGFAM_comparison_of_second {l a b H J A C ε : ℝ} {d f : ℝ → ℝ}
    (hl : 0 ≤ l) (hla : l < a) (hab : a < b) (hbH : b ≤ H) (hbJ : b ≤ J)
    (hd : ContDiffOn ℝ 3 d (Icc 0 H)) (hf : ContDiffOn ℝ 3 f (Icc 0 J))
    (hA : 0 ≤ A) (hC : 0 ≤ C) (he : 0 ≤ ε)
    (hLeft : ∀ i ≤ 1, |iteratedDerivWithin i d (Icc l a) a -
      iteratedDerivWithin i f (Icc 0 J) a| ≤ A*ε)
    (hSecond : ∀ z ∈ Icc a b, |iteratedDerivWithin 2 d (Icc a b) z -
      iteratedDerivWithin 2 f (Icc 0 J) z| ≤ C*ε) :
    ∀ i ≤ 2, ∀ z ∈ Icc a b, |iteratedDerivWithin i d (Icc a b) z -
      iteratedDerivWithin i f (Icc 0 J) z| ≤ (1+J)^2*(A+C)*ε := by
  let I := Icc a b
  let T := Icc 0 J
  let g := fun i z => iteratedDerivWithin i d I z - iteratedDerivWithin i f T z
  have ha := hl.trans_lt hla
  have hJ := (ha.trans hab).trans_le hbJ
  have hH := (ha.trans hab).trans_le hbH
  have haI : a ∈ I := ⟨le_rfl,hab.le⟩
  have hI : I ⊆ T := Icc_subset_Icc ha.le hbJ
  have hdI := hd.mono (Icc_subset_Icc ha.le hbH)
  have hbase (i : ℕ) (hi : i ≤ 1) : |g i a| ≤ A*ε := by
    have transfer {x y : ℝ} (hxy : x < y) (hxyH : Icc x y ⊆ Icc 0 H) (hx : a ∈ Icc x y) :
        iteratedDerivWithin i d (Icc x y) a = iteratedDerivWithin i d (Icc 0 H) a := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hxyH (uniqueDiffOn_Icc hxy) (uniqueDiffOn_Icc hH)
        (hd.of_le (by exact_mod_cast (show i ≤ 3 by omega))) hx]
    simpa only [g,I,T,transfer hla (Icc_subset_Icc hl (hab.le.trans hbH)) (right_mem_Icc.mpr hla.le),
      transfer hab (Icc_subset_Icc ha.le hbH) haI] using hLeft i hi
  have step (i : ℕ) (hi : i ≤ 1) {B : ℝ} (hB : 0 ≤ B)
      (hNext : ∀ z ∈ I, |g (i+1) z| ≤ B*ε) (z : ℝ) (hz : z ∈ I) :
      |g i z| ≤ (A+B*J)*ε := by
    have hD := hdI.differentiableOn_iteratedDerivWithin (m := i)
      (by exact_mod_cast (show i < 3 by omega)) (uniqueDiffOn_Icc hab)
    have hF := hf.differentiableOn_iteratedDerivWithin (m := i)
      (by exact_mod_cast (show i < 3 by omega)) (uniqueDiffOn_Icc hJ)
    have hDiff : DifferentiableOn ℝ (g i) I := hD.sub (hF.mono hI)
    have hder (v : ℝ) (hv : v ∈ I) : ‖derivWithin (g i) I v‖ ≤ B*ε := by
      change ‖derivWithin (fun x => _ - _) I v‖ ≤ _
      rw [derivWithin_fun_sub (hD _ hv) (hF.mono hI _ hv),derivWithin_subset hI
        (uniqueDiffOn_Icc hab v hv) (hF v (hI hv)),Real.norm_eq_abs]
      simpa only [g,iteratedDerivWithin_succ] using hNext v hv
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le hDiff hder haI hz
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz.1)] at h
    have hlim := mul_le_mul_of_nonneg_left (show z-a ≤ J by linarith only [hz.2,hbJ,ha])
      (mul_nonneg hB he)
    calc
      _ ≤ |g i z-g i a| + |g i a| := by simpa using abs_add_le (g i z-g i a) (g i a)
      _ ≤ _ := by linarith only [hbase i hi,h,hlim]
  have h₁ := step 1 le_rfl hC hSecond
  have h₀ := step 0 (by decide) (add_nonneg hA (mul_nonneg hC hJ.le)) h₁
  have hAJ := mul_nonneg hA hJ.le
  have hCJ := mul_nonneg hC hJ.le
  have hAJ₂ := mul_nonneg hA (sq_nonneg J)
  have hCJ₂ := mul_nonneg hC (sq_nonneg J)
  intro i hi z hz
  interval_cases i
  · exact (h₀ z hz).trans (mul_le_mul_of_nonneg_right (by nlinarith only [hJ,hA,hC,hAJ,hCJ,hAJ₂,hCJ₂]) he)
  · exact (h₁ z hz).trans (mul_le_mul_of_nonneg_right (by nlinarith only [hJ,hA,hC,hAJ,hCJ,hAJ₂,hCJ₂]) he)
  · exact (hSecond z hz).trans (mul_le_mul_of_nonneg_right (by nlinarith only [hJ,hA,hC,hAJ,hCJ,hAJ₂,hCJ₂]) he)

end CriticalCollapse.Cond
