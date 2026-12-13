module

public import CriticalCollapse.Proofs.Rho260.Ext3Jets

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Rho254

/-- Graph node C3-CT-MAIN#rho-extension (307): the absolute
sum of the differentiated reflection coefficients is A_m. -/
theorem ext3D_abs_sum (m : ℕ) : ∑ j, |ext3D m j| = ext3A m := by
  apply Finset.sum_congr rfl
  intro j _
  simp only [ext3D,abs_mul,abs_pow,abs_neg,abs_of_pos (ext3Lam_mem j).1]

/-- Graph node C3-CT-MAIN#rho-extension: the maximum
classical C^k norm grows by at most the absolute constant 4929, for k≤3. -/
theorem ext3_ckNorm {ρ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hρ : 0 < ρ) (hk : k ≤ 3) (hf : ContDiffOn ℝ k f (Icc 0 ρ)) :
    ckNorm k (2*ρ) (ext3 ρ f) ≤ cE * ckNorm k ρ f := by
  have hjets := (ext3_Ck_and_jets hρ hk hf).2
  apply ckNorm_le (mul_nonneg (by norm_num [cE]) ckNorm_nonneg)
  intro m hm x hx
  rw [hjets m hm hx]
  have h := reflExt_abs_le hρ (ext3D_sum (hm.trans hk))
    (fun t ht => abs_le_ckNorm hf hm ht) hx
  rw [ext3D_abs_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_right (ext3A_le_cE.2 m (hm.trans hk)) ckNorm_nonneg)

/-- Graph node C3-CT-MAIN#rho-extension: weighted
quotient sets depend only on the indicated jets on their named domain. -/
theorem wSet_congr_jets {m n : ℕ} {α L : ℝ} {f g : ℝ → ℝ}
    (he : EqOn (iteratedDerivWithin m f (Icc 0 L))
      (iteratedDerivWithin n g (Icc 0 L)) (Icc 0 L)) :
    wSet m α L f = wSet n α L g := by
  ext z
  constructor
  · rintro ⟨x,y,hx0,hxL,hy0,hyL,hxy,hxy2,rfl⟩
    refine ⟨x,y,hx0,hxL,hy0,hyL,hxy,hxy2,?_⟩
    rw [he ⟨hx0.le,hxL⟩,he ⟨hy0,hyL⟩]
  · rintro ⟨x,y,hx0,hxL,hy0,hyL,hxy,hxy2,rfl⟩
    refine ⟨x,y,hx0,hxL,hy0,hyL,hxy,hxy2,?_⟩
    rw [he ⟨hx0.le,hxL⟩,he ⟨hy0,hyL⟩]

/-- Graph node C3-CT-MAIN#rho-extension: REFL
applied to the actual m-th within-domain derivative gives the weighted bound
with coefficient 2^(2-alpha) A_m. -/
theorem ext3_wSemi {ρ α : ℝ} {f : ℝ → ℝ} {m : ℕ}
    (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hm : m ≤ 3)
    (hf : ContDiffOn ℝ m f (Icc 0 ρ)) (hb : BddAbove (wSet m α ρ f)) :
    BddAbove (wSet m α (2*ρ) (ext3 ρ f)) ∧
      wSemi m α (2*ρ) (ext3 ρ f) ≤ (2:ℝ)^(2-α) * ext3A m * wSemi m α ρ f := by
  let q := iteratedDerivWithin m f (Icc 0 ρ)
  have hin : wSet m α ρ f = wSet 0 α ρ q :=
    wSet_congr_jets (by intro x hx; simp only [iteratedDerivWithin_zero,q])
  have hout : wSet m α (2*ρ) (ext3 ρ f) =
      wSet 0 α (2*ρ) (reflExt ρ (ext3D m) q) :=
    wSet_congr_jets (by
      simpa only [iteratedDerivWithin_zero] using (ext3_Ck_and_jets hρ hm hf).2 m le_rfl)
  have h := reflExt_wSemi hα0 hα1 hρ (ext3D_sum hm) (hin ▸ hb)
  rw [ext3D_abs_sum] at h
  simpa only [wSemi,← hout,← hin] using h

/-- Graph node C3-CT-MAIN#rho-extension (317–321):
E_3 is bounded on Y with the exact second weighted constant and absolute full-norm constant. -/
theorem ext3_memY {ρ α : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hα : 1/2 < α ∧ α < 1) (hf : MemY α ρ f) :
    MemY α (2*ρ) (ext3 ρ f) ∧
      ySemi α (2*ρ) (ext3 ρ f) ≤ (2:ℝ)^(2-α)*369*ySemi α ρ f ∧
      yNorm α (2*ρ) (ext3 ρ f) ≤ cE*yNorm α ρ f := by
  obtain ⟨hb,hs⟩ := ext3_wSemi hρ (by linarith [hα.1]) hα.2.le (m := 2) (by norm_num : (2:ℕ) ≤ 3) hf.1 hf.2
  rw [ext3A_values.2.2.1] at hs
  have hp : (2:ℝ)^(2-α) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2-α ≤ (2:ℝ) by linarith [hα.1])
    norm_num at h ⊢
    exact h
  have hc : (2:ℝ)^(2-α)*369 ≤ cE := by unfold cE; nlinarith
  refine ⟨⟨(ext3_Ck_and_jets hρ (by norm_num : (2:ℕ) ≤ 3) hf.1).1,hb⟩,hs,?_⟩
  have hsemi := hs.trans (mul_le_mul_of_nonneg_right hc ySemi_nonneg)
  have hsum := add_le_add (ext3_ckNorm hρ (by norm_num : (2:ℕ) ≤ 3) hf.1) hsemi
  simpa only [yNorm,ySemi,mul_add] using hsum

/-- Graph node C3-CT-MAIN#rho-extension (317–321):
E_3 is bounded on Y^3 with the exact third weighted constant and the same full-norm constant. -/
theorem ext3_memY3 {ρ α : ℝ} {f : ℝ → ℝ}
    (hρ : 0 < ρ) (hα : 1/2 < α ∧ α < 1) (hf : MemY3 α ρ f) :
    MemY3 α (2*ρ) (ext3 ρ f) ∧
      y3Semi α (2*ρ) (ext3 ρ f) ≤ (2:ℝ)^(2-α)*111*y3Semi α ρ f ∧
      y3Norm α (2*ρ) (ext3 ρ f) ≤ cE*y3Norm α ρ f := by
  obtain ⟨hb,hs⟩ := ext3_wSemi hρ (by linarith [hα.1]) hα.2.le (m := 3) le_rfl hf.1 hf.2
  rw [ext3A_values.2.2.2] at hs
  have hp : (2:ℝ)^(2-α) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2-α ≤ (2:ℝ) by linarith [hα.1])
    norm_num at h ⊢
    exact h
  have hc : (2:ℝ)^(2-α)*111 ≤ cE := by unfold cE; nlinarith
  refine ⟨⟨(ext3_Ck_and_jets hρ le_rfl hf.1).1,hb⟩,hs,?_⟩
  have hsemi := hs.trans (mul_le_mul_of_nonneg_right hc wSemi_nonneg)
  have hsum := add_le_add (ext3_ckNorm hρ le_rfl hf.1) hsemi
  simpa only [y3Norm,y3Semi,mul_add] using hsum

end CriticalCollapse.Rho260
