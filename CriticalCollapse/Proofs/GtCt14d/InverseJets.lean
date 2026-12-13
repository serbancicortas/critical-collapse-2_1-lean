module

public import CriticalCollapse.Proofs.GtCt14d.ScalarSource
public import CriticalCollapse.Proofs.GtCt14d.JetBounds

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b

/-- Graph node GT-CT-14 (proof L.356): inverse values are Lipschitz on the half-line
bounded below by one half. -/
theorem inverse_comparison {a b ε : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b)
    (hε : |a - b| ≤ ε) : |a⁻¹| ≤ 2 ∧ |a⁻¹ - b⁻¹| ≤ 4 * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ba : |a⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr ha0)]
    calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ha
      _ = 2 := by norm_num
  have bb : |b⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr hb0)]
    calc _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hb
      _ = 2 := by norm_num
  refine ⟨ba, ?_⟩
  have he : a⁻¹ - b⁻¹ = (b - a) * a⁻¹ * b⁻¹ := by field_simp
  rw [he, abs_mul, abs_mul, abs_sub_comm b a]
  calc _ ≤ ε * 2 * 2 := by gcongr
    _ = _ := by ring

/-- Graph node GT-CT-14 (proof L.356): the inverse is uniformly bounded on first jets. -/
theorem jetBound_inv_one {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (cf : ContDiffOn ℝ 2 f D)
    (bf : JetDist 2 D f (fun _ => 0) M) (hf : ∀ p ∈ D, 1 / 2 ≤ f p) :
    JetDist 1 D (fun q => (f q)⁻¹) (fun _ => 0) (4 * (M + 1)) := by
  apply jetBound_one
  · intro p hp
    have hh := (inverse_comparison (hf p hp) (hf p hp) (by simp : |f p - f p| ≤ 0)).1
    linarith
  · intro p hp d
    have hf0 : f p ≠ 0 := by linarith [hf p hp]
    rw [pd_inv hu (cf.differentiableOn two_ne_zero) d hp hf0]
    simp only [abs_mul, abs_neg]
    have bi := (inverse_comparison (hf p hp) (hf p hp) (by simp : |f p - f p| ≤ 0)).1
    have bd : |pd D d f p| ≤ M := by simpa using (bf.pd_zero d).zero p hp
    calc _ ≤ 2 * 2 * M := by gcongr
      _ ≤ 4 * (M + 1) := by linarith

/-- Graph node GT-CT-14 (proof L.356): inverse first jets have comparison constant
`20(M+1)` on functions bounded below by one half. -/
theorem jetDist_inv_one {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ}
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (cf : ContDiffOn ℝ 2 f D) (cg : ContDiffOn ℝ 2 g D)
    (bg : JetDist 2 D g (fun _ => 0) M) (h : JetDist 2 D f g ε)
    (hf : ∀ p ∈ D, 1 / 2 ≤ f p) (hg : ∀ p ∈ D, 1 / 2 ≤ g p) :
    JetDist 1 D (fun q => (f q)⁻¹) (fun q => (g q)⁻¹) (20 * (M + 1) * ε) := by
  have bv : ∀ p ∈ D, |(f p)⁻¹ - (g p)⁻¹| ≤ 4 * ε := fun p hp =>
    (inverse_comparison (hf p hp) (hg p hp) (h.zero p hp)).2
  have bd : ∀ d : Bool, JetDist 0 D (pd D d (fun q => (f q)⁻¹))
      (pd D d (fun q => (g q)⁻¹)) (20 * (M + 1) * ε) := by
    intro d p hp
    have hf0 : f p ≠ 0 := by linarith [hf p hp]
    have hg0 : g p ≠ 0 := by linarith [hg p hp]
    have bi := (inverse_comparison (hf p hp) (hg p hp) (h.zero p hp)).1
    have bj := (inverse_comparison (hg p hp) (hf p hp) ((h.symm).zero p hp)).1
    have bsq : |(f p)⁻¹ * (f p)⁻¹ - (g p)⁻¹ * (g p)⁻¹| ≤ 16 * ε := by
      have hh := abs_mul_sub_mul_bound bi bj (bv p hp) (bv p hp)
      nlinarith
    have bisq : |(f p)⁻¹ * (f p)⁻¹| ≤ 4 := by
      rw [abs_mul]
      nlinarith [mul_le_mul bi bi (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := abs_mul_sub_mul_bound bisq
      (show |pd D d g p| ≤ M by simpa using (bg.pd_zero d).zero p hp)
      bsq ((h.pd d).zero p hp)
    rw [pd_inv hu (cf.differentiableOn two_ne_zero) d hp hf0,
      pd_inv hu (cg.differentiableOn two_ne_zero) d hp hg0]
    have he : -(f p)⁻¹ * (f p)⁻¹ * pd D d f p - (-(g p)⁻¹ * (g p)⁻¹ * pd D d g p) =
        -((f p)⁻¹ * (f p)⁻¹ * pd D d f p - (g p)⁻¹ * (g p)⁻¹ * pd D d g p) := by ring
    rw [he, abs_neg]
    exact hh.trans (by nlinarith)
  exact ⟨fun p hp => (bv p hp).trans (by nlinarith), bd true, bd false⟩

end CriticalCollapse.GtCt14
