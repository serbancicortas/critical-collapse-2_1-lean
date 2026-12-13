module

public import CriticalCollapse.Proofs.Rho260.C3Estimates
public import CriticalCollapse.Proofs.Pers270.HalfOpen

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set Filter Topology YClass

/-- Graph node GT-CT-CEXT#stage1, endpoint closure:
a uniform classical norm on the strictly shorter intervals bounds the
closed-interval norm, provided the function is classically regular there. -/
theorem ckNorm_le_of_uniform_restrictions {k : ℕ} {ℓ C : ℝ} {f : ℝ → ℝ}
    (hℓ : 0 < ℓ) (hC : 0 ≤ C) (hf : ContDiffOn ℝ k f (Icc 0 ℓ))
    (hb : ∀ b ∈ Ioo 0 ℓ, ckNorm k b f ≤ C) : ckNorm k ℓ f ≤ C := by
  apply ckNorm_le hC
  intro j hj x hx
  have hc : ContinuousOn (fun x => |iteratedDerivWithin j f (Icc 0 ℓ) x|) (Icc 0 ℓ) :=
    (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hℓ)).abs
  have hxcl : x ∈ closure (Ico 0 ℓ) := by rw [closure_Ico hℓ.ne]; exact hx
  apply ContinuousWithinAt.closure_le hxcl
    ((hc x hx).mono Ico_subset_Icc_self) continuousWithinAt_const
  intro y hy
  obtain ⟨b,hyb,hbℓ⟩ := exists_between (max_lt hy.2 hℓ : max y 0 < ℓ)
  have hb0 : 0 < b := (le_max_right _ _).trans_lt hyb
  have hyb' : y ≤ b := (le_max_left _ _).trans hyb.le
  rw [← Rho260.iteratedDerivWithin_restrict hb0 hbℓ.le hf hj ⟨hy.1,hyb'⟩]
  exact (abs_le_ckNorm (hf.mono (Icc_subset_Icc le_rfl hbℓ.le)) hj ⟨hy.1,hyb'⟩).trans
    (hb b ⟨hb0,hbℓ⟩)

/-- Graph node GT-CT-CEXT#stage1, endpoint closure of the weighted
seminorm: contracting both points towards the vertex
preserves the small-pair condition and closes every weighted quotient. -/
theorem memY_of_uniform_restrictions {α ℓ C : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hℓ : 0 < ℓ) (hC : 0 ≤ C)
    (hf : ContDiffOn ℝ 2 f (Icc 0 ℓ))
    (hb : ∀ b ∈ Ioo 0 ℓ, MemY α b f ∧ yNorm α b f ≤ C) :
    MemY α ℓ f ∧ yNorm α ℓ f ≤ 2*C := by
  have hck : ckNorm 2 ℓ f ≤ C := ckNorm_le_of_uniform_restrictions hℓ hC hf (by
    intro b hb'
    have hn := (hb b hb').2
    have hs := ySemi_nonneg (α := α) (ℓ := b) (f := f)
    dsimp only [yNorm] at hn
    linarith)
  have hquot : ∀ x y : ℝ, 0 < x → x ≤ ℓ → 0 ≤ y → y ≤ ℓ →
      0 < |x-y| → |x-y| ≤ x/2 →
      x^(1/2:ℝ)*|iteratedDerivWithin 2 f (Icc 0 ℓ) x-
        iteratedDerivWithin 2 f (Icc 0 ℓ) y| ≤ C*|x-y|^α := by
    intro x y hx hxℓ hy hyℓ hxy hsmall
    let F := iteratedDerivWithin 2 f (Icc 0 ℓ)
    have hc : ContinuousOn F (Icc 0 ℓ) :=
      hf.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hℓ)
    have hmap (z : ℝ) (hz : z ∈ Icc 0 ℓ) : MapsTo (fun t => t*z) (Icc (0:ℝ) 1) (Icc 0 ℓ) := by
      intro t ht
      exact ⟨mul_nonneg ht.1 hz.1,(mul_le_of_le_one_left hz.1 ht.2).trans hz.2⟩
    have hleft : ContinuousOn (fun t : ℝ => (t*x)^(1/2:ℝ)*|F (t*x)-F (t*y)|) (Icc 0 1) :=
      (((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/2)).comp
        (continuous_id.mul_const x)).continuousOn).mul
        ((hc.comp (continuous_id.mul_const x).continuousOn (hmap x ⟨hx.le,hxℓ⟩)).sub
          (hc.comp (continuous_id.mul_const y).continuousOn (hmap y ⟨hy,hyℓ⟩))).abs
    have hright : Continuous (fun t : ℝ => C*|t*x-t*y|^α) :=
      continuous_const.mul ((Real.continuous_rpow_const hα.le).comp
        ((continuous_id.mul_const x).sub (continuous_id.mul_const y)).abs)
    have hcl : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; norm_num
    have hle := ContinuousWithinAt.closure_le hcl
      ((hleft 1 (by norm_num)).mono Ioo_subset_Icc_self)
      hright.continuousAt.continuousWithinAt (fun t ht => ?_)
    · simpa only [one_mul,F] using hle
    have htx : 0 < t*x := mul_pos ht.1 hx
    have htxℓ : t*x < ℓ := (mul_lt_of_lt_one_left hx ht.2).trans_le hxℓ
    have htyℓ : t*y < ℓ := by
      by_cases hy0 : y = 0
      · simpa [hy0] using hℓ
      · exact (mul_lt_of_lt_one_left (lt_of_le_of_ne hy (Ne.symm hy0)) ht.2).trans_le hyℓ
    obtain ⟨b,hbmax,hbℓ⟩ := exists_between (max_lt htxℓ htyℓ)
    have hb0 : 0 < b := htx.trans ((le_max_left _ _).trans_lt hbmax)
    have hxB : t*x ≤ b := (le_max_left _ _).trans hbmax.le
    have hyB : t*y ≤ b := (le_max_right _ _).trans hbmax.le
    have hdist : |t*x-t*y| = t*|x-y| := by rw [← mul_sub,abs_mul,abs_of_pos ht.1]
    have hdist0 : 0 < |t*x-t*y| := by rw [hdist]; exact mul_pos ht.1 hxy
    have hdistS : |t*x-t*y| ≤ t*x/2 := by rw [hdist]; nlinarith
    have hn := (hb b ⟨hb0,hbℓ⟩).2
    have hsemi : ySemi α b f ≤ C := by
      have hcn := ckNorm_nonneg (k := 2) (ℓ := b) (f := f)
      dsimp only [yNorm] at hn
      linarith
    have hbound := le_wSemi (hb b ⟨hb0,hbℓ⟩).1.2 htx hxB
      (mul_nonneg ht.1.le hy) hyB hdist0 hdistS
    have he1 := Rho260.iteratedDerivWithin_restrict hb0 hbℓ.le hf (show 2 ≤ 2 from le_rfl)
      ⟨htx.le,hxB⟩
    have he2 := Rho260.iteratedDerivWithin_restrict hb0 hbℓ.le hf (show 2 ≤ 2 from le_rfl)
      ⟨mul_nonneg ht.1.le hy,hyB⟩
    rw [he1,he2] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right hsemi (Real.rpow_nonneg hdist0.le α))
  have hs := wSemi_le (m := 2) hC hquot
  exact ⟨⟨hf,hs.1⟩,by dsimp only [yNorm,ySemi]; linarith [hs.2]⟩

end CriticalCollapse.Cxt273
