module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Source main-2026-12-04.tex L.2796: on a fixed outgoing slice,
subtract the quadratic Taylor polynomial whose coefficients are the
matched ingoing jets. -/
noncomputable def exteriorPsi (f : ℝ → ℝ) (a : ℕ → ℝ) (w : ℝ) : ℝ :=
  f w - a 0 - w * a 1 - w ^ 2 / 2 * a 2

/-- Graph node P66-CORNER (P66-CLOSE §4.2, C3): elementary within-interval
mean-value bound, used successively on the three remainder derivatives. -/
theorem meanValue_zero {W M : ℝ} {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 W, HasDerivWithinAt f (g x) (Icc 0 W) x)
    (h0 : f 0 = 0) (hM : ∀ x ∈ Icc 0 W, |g x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 W) : |f x| ≤ M * x := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun y hy => by simpa only [Real.norm_eq_abs] using hM y (Ico_subset_Icc_self hy)) x hx
  simpa only [h0, sub_zero, Real.norm_eq_abs] using h

/-- Graph node P66-CORNER (P66-CLOSE §4.2, C3): a third-derivative bound
and vanishing first three jets imply the cubic, quadratic and linear
bounds. All derivative statements are within the closed interval. -/
theorem cubicRemainder_bound {W M : ℝ} (hM : 0 ≤ M)
    {g₀ g₁ g₂ g₃ : ℝ → ℝ}
    (h₀ : ∀ x ∈ Icc 0 W, HasDerivWithinAt g₀ (g₁ x) (Icc 0 W) x)
    (h₁ : ∀ x ∈ Icc 0 W, HasDerivWithinAt g₁ (g₂ x) (Icc 0 W) x)
    (h₂ : ∀ x ∈ Icc 0 W, HasDerivWithinAt g₂ (g₃ x) (Icc 0 W) x)
    (hz₀ : g₀ 0 = 0) (hz₁ : g₁ 0 = 0) (hz₂ : g₂ 0 = 0)
    (hb : ∀ x ∈ Icc 0 W, |g₃ x| ≤ M) :
    ∀ x ∈ Icc 0 W,
      |g₀ x| ≤ M * x ^ 3 ∧ |g₁ x| ≤ M * x ^ 2 ∧ |g₂ x| ≤ M * x := by
  have b₂ : ∀ x ∈ Icc 0 W, |g₂ x| ≤ M * x :=
    fun x hx => meanValue_zero h₂ hz₂ hb hx
  have b₁ : ∀ x ∈ Icc 0 W, |g₁ x| ≤ M * x ^ 2 := by
    intro x hx
    have sub : Icc (0 : ℝ) x ⊆ Icc 0 W := Icc_subset_Icc_right hx.2
    have h := meanValue_zero (fun y hy => (h₁ y (sub hy)).mono sub) hz₁
      (fun y hy => (b₂ y (sub hy)).trans (mul_le_mul_of_nonneg_left hy.2 hM))
      (right_mem_Icc.mpr hx.1)
    convert h using 1
    ring
  intro x hx
  have sub : Icc (0 : ℝ) x ⊆ Icc 0 W := Icc_subset_Icc_right hx.2
  have h := meanValue_zero (fun y hy => (h₀ y (sub hy)).mono sub) hz₀
    (fun y hy => (b₁ y (sub hy)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 2) hM))
    (right_mem_Icc.mpr hx.1)
  refine ⟨?_, b₁ x hx, b₂ x hx⟩
  convert h using 1
  ring

/-- Graph node P66-CORNER (P66-CLOSE §4.2, C3; TeX L.2799): the outgoing
scalar Taylor remainder has all three printed bounds, from a classical
C3 datum and its matching corner coefficients. -/
theorem exteriorPsi_taylor {W M : ℝ} (hW : 0 < W) (hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Icc 0 W))
    (hb : ∀ x ∈ Icc 0 W, |iteratedDerivWithin 3 f (Icc 0 W) x| ≤ M)
    {a : ℕ → ℝ}
    (ha : ∀ j ≤ 2, a j = iteratedDerivWithin j f (Icc 0 W) 0) :
    ∀ x ∈ Icc 0 W,
      |exteriorPsi f a x| ≤ M * x ^ 3 ∧
      |derivWithin (exteriorPsi f a) (Icc 0 W) x| ≤ M * x ^ 2 ∧
      |iteratedDerivWithin 2 (exteriorPsi f a) (Icc 0 W) x| ≤ M * x := by
  let S := Icc (0 : ℝ) W
  let d := fun j => iteratedDerivWithin j f S
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hW
  have hd (j : ℕ) (hj : j < 3) (x : ℝ) (hx : x ∈ S) :
      HasDerivWithinAt (d j) (d (j+1) x) S x := by
    have hdiff := hf.differentiableOn_iteratedDerivWithin
      (show (j : WithTop ℕ∞) < 3 by exact_mod_cast hj) hS x hx
    simpa only [d, iteratedDerivWithin_succ] using hdiff.hasDerivWithinAt
  let g₁ := fun x => d 1 x - a 1 - x * a 2
  let g₂ := fun x => d 2 x - a 2
  have h₀ (x : ℝ) (hx : x ∈ S) :
      HasDerivWithinAt (exteriorPsi f a) (g₁ x) S x := by
    have h := (((hd 0 (by omega) x hx).sub_const (a 0)).sub
      ((hasDerivWithinAt_id x S).mul_const (a 1))).sub
      ((((hasDerivWithinAt_id x S).pow 2).div_const 2).mul_const (a 2))
    convert h using 1
    · funext y
      simp only [exteriorPsi, d, iteratedDerivWithin_zero, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp only [g₁, d, Nat.cast_ofNat, id_eq]
      ring
  have h₁ (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt g₁ (g₂ x) S x := by
    have h := ((hd 1 (by omega) x hx).sub_const (a 1)).sub
      ((hasDerivWithinAt_id x S).mul_const (a 2))
    convert h using 1 <;> simp only [g₁, g₂, Pi.sub_def, id_eq]
    ring
  have h₂ (x : ℝ) (hx : x ∈ S) : HasDerivWithinAt g₂ (d 3 x) S x :=
    (hd 2 (by omega) x hx).sub_const (a 2)
  have eq₁ : EqOn (derivWithin (exteriorPsi f a) S) g₁ S :=
    fun x hx => (h₀ x hx).derivWithin (hS x hx)
  have eq₂ (x : ℝ) (hx : x ∈ S) :
      iteratedDerivWithin 2 (exteriorPsi f a) S x = g₂ x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ]
    simp only [iteratedDerivWithin_one]
    rw [derivWithin_congr eq₁ (eq₁ hx)]
    exact (h₁ x hx).derivWithin (hS x hx)
  have hz₀ : exteriorPsi f a 0 = 0 := by
    have := ha 0 (by omega)
    simpa [exteriorPsi] using sub_eq_zero.mpr this.symm
  have hz₁ : g₁ 0 = 0 := by
    dsimp only [g₁]
    rw [show d 1 0 = a 1 from (ha 1 (by omega)).symm]
    simp
  have hz₂ : g₂ 0 = 0 := by
    dsimp only [g₂]
    rw [show d 2 0 = a 2 from (ha 2 (by omega)).symm]
    simp
  have b := cubicRemainder_bound hM h₀ h₁ h₂ hz₀ hz₁ hz₂ hb
  intro x hx
  change |exteriorPsi f a x| ≤ M * x ^ 3 ∧
    |derivWithin (exteriorPsi f a) S x| ≤ M * x ^ 2 ∧
    |iteratedDerivWithin 2 (exteriorPsi f a) S x| ≤ M * x
  rw [eq₁ hx, eq₂ x hx]
  exact b x hx

end CriticalCollapse.P66ExtA
