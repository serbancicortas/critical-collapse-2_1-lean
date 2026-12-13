module

public import Mathlib

/-!
# Fwd284 — localisation lemmas for H4-AREA / C3-D1 (overlap gluing)

Source: (Lemma C-3, assembly of the Hölder clause on all of
`[0,R_eps]` from an inner smooth piece and the outer H4 step-5 piece) (the solution is C^∞ away from `V = 0` up to `Γ`; on `[V_C(u_eps),V_0]`
the C⁴ radius / C^{3,α_n} scalar statements of H4-GLUE and H4-AREA#radius-diffeo).

All derivatives are within-domain; no global `ContDiff` premise is used.
-/

@[expose] public section
namespace CriticalCollapse.Fwd284
open Set

/-- H4-AREA:
classical `C^k` regularity on a half-open inner interval `[a,e)` and on an overlapping
closed outer interval `[c,b]` (`c < e`) glues to `C^k` on the whole closed interval
`[a,b]`, with within-domain derivatives. -/
theorem h4Area_contDiffOn_glue {k : WithTop ℕ∞} {f : ℝ → ℝ} {a c e b : ℝ}
    (hce : c < e) (hfL : ContDiffOn ℝ k f (Ico a e)) (hfR : ContDiffOn ℝ k f (Icc c b)) :
    ContDiffOn ℝ k f (Icc a b) := by
  apply contDiffOn_of_locally_contDiffOn
  intro x _
  by_cases hxe : x < e
  · refine ⟨Iio e, isOpen_Iio, hxe, hfL.mono ?_⟩
    rintro y ⟨⟨hy1, _⟩, hy2⟩
    exact ⟨hy1, hy2⟩
  · refine ⟨Ioi c, isOpen_Ioi, lt_of_lt_of_le hce (not_lt.1 hxe), hfR.mono ?_⟩
    rintro y ⟨⟨_, hy2⟩, hy3⟩
    exact ⟨le_of_lt hy3, hy2⟩

/-- H4-AREA (within-domain convention):
for a function of class `C^k` on `t`, its `m`-th within-derivative (`m ≤ k`) on a
uniquely-differentiable subset `s ⊆ t` agrees on `s` with the one taken in `t`. -/
theorem h4Area_iteratedDerivWithin_subset {m : ℕ} {k : WithTop ℕ∞} {f : ℝ → ℝ} {s t : Set ℝ}
    (hst : s ⊆ t) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ k f t)
    (hm : (m : WithTop ℕ∞) ≤ k) {x : ℝ} (hx : x ∈ s) :
    iteratedDerivWithin m f s x = iteratedDerivWithin m f t x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hst hs ht (hf.of_le hm) hx]

/-- H4-AREA ("f_eps''' is C¹, hence γ-Hölder"): if `f`
is `C^{m+1}` on a compact interval `[a,c]`, then its `m`-th within-derivative is
`γ`-Hölder there for every `γ ≤ 1`, with a constant depending on `f`, `a`, `c`. -/
theorem h4Area_iteratedDerivWithin_holder_of_contDiffOn {m : ℕ} {f : ℝ → ℝ} {a c γ : ℝ}
    (hac : a < c) (hγ1 : γ ≤ 1)
    (hf : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f (Icc a c)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ Icc a c, ∀ y ∈ Icc a c,
      |iteratedDerivWithin m f (Icc a c) x - iteratedDerivWithin m f (Icc a c) y| ≤
        A * |x - y| ^ γ := by
  have hU : UniqueDiffOn ℝ (Icc a c) := uniqueDiffOn_Icc hac
  have hcont : ContinuousOn (iteratedDerivWithin (m + 1) f (Icc a c)) (Icc a c) :=
    hf.continuousOn_iteratedDerivWithin le_rfl hU
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin m f (Icc a c)) (Icc a c) :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self m) hU
  have hbound : ∀ x ∈ Icc a c,
      ‖derivWithin (iteratedDerivWithin m f (Icc a c)) (Icc a c) x‖ ≤ max M 0 := by
    intro x hx
    rw [← iteratedDerivWithin_succ]
    exact (hM x hx).trans (le_max_left _ _)
  refine ⟨max M 0 * (c - a) ^ (1 - γ), by positivity, ?_⟩
  intro x hx y hy
  have hmvt := (convex_Icc a c).norm_image_sub_le_of_norm_derivWithin_le hdiff hbound hy hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hxy : |x - y| ≤ c - a := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hpow : |x - y| ≤ (c - a) ^ (1 - γ) * |x - y| ^ γ := by
    rcases (abs_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc |x - y| = |x - y| ^ (1 - γ) * |x - y| ^ γ := by
            rw [← Real.rpow_add hpos]; simp
        _ ≤ (c - a) ^ (1 - γ) * |x - y| ^ γ := by
            gcongr
  calc |iteratedDerivWithin m f (Icc a c) x - iteratedDerivWithin m f (Icc a c) y|
      ≤ max M 0 * |x - y| := by simpa [abs_sub_comm] using hmvt
    _ ≤ max M 0 * ((c - a) ^ (1 - γ) * |x - y| ^ γ) :=
        mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    _ = max M 0 * (c - a) ^ (1 - γ) * |x - y| ^ γ := by ring

/-- H4-AREA / C3-D1 (Lemma C-3): pairwise
`γ`-Hölder bounds of one function on two overlapping closed intervals `[a,c']` and `[c,b]`
(`c ≤ c'`) give one pairwise `γ`-Hölder bound on `[a,b]`. -/
theorem h4Area_holder_glue {g : ℝ → ℝ} {a c c' b γ A B : ℝ}
    (hγ : 0 ≤ γ) (hcc' : c ≤ c') (hac : a ≤ c) (hc'b : c' ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : ∀ x ∈ Icc a c', ∀ y ∈ Icc a c', |g x - g y| ≤ A * |x - y| ^ γ)
    (hR : ∀ x ∈ Icc c b, ∀ y ∈ Icc c b, |g x - g y| ≤ B * |x - y| ^ γ) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ (A + B) * |x - y| ^ γ := by
  -- ordered case
  have ordered : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      |g x - g y| ≤ (A + B) * |x - y| ^ γ := by
    intro x hx y hy hxy
    have hp : 0 ≤ |x - y| ^ γ := Real.rpow_nonneg (abs_nonneg _) _
    by_cases hyc : y ≤ c'
    · exact (hL x ⟨hx.1, hxy.trans hyc⟩ y ⟨hy.1, hyc⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hp)
    by_cases hcx : c ≤ x
    · exact (hR x ⟨hcx, hx.2⟩ y ⟨hcx.trans hxy, hy.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hp)
    rw [not_le] at hyc hcx
    have h1 := hL x ⟨hx.1, hcx.le.trans hcc'⟩ c ⟨hac, hcc'⟩
    have h2 := hR c ⟨le_rfl, hcc'.trans hc'b⟩ y ⟨(hcc'.trans hyc.le), hy.2⟩
    have hd1 : |x - c| ≤ |x - y| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hd2 : |c - y| ≤ |x - y| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    calc |g x - g y| ≤ |g x - g c| + |g c - g y| := abs_sub_le _ _ _
      _ ≤ A * |x - c| ^ γ + B * |c - y| ^ γ := add_le_add h1 h2
      _ ≤ A * |x - y| ^ γ + B * |x - y| ^ γ := add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd1 hγ) hA)
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hd2 hγ) hB)
      _ = (A + B) * |x - y| ^ γ := by ring
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact ordered x hx y hy hxy
  · rw [abs_sub_comm (g x), abs_sub_comm x]
    exact ordered y hy x hx hyx

end CriticalCollapse.Fwd284
