module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-EXT (H4-CHECK L237–246): the first three
within-domain square-root jets are determined by the radius jets.
This is the source square root, not an additional regularity input. -/
theorem h4Ext_sqrt_jets {a b x : ℝ} {r : ℝ → ℝ} (hab : a < b)
    (hr : ContDiffOn ℝ 3 r (Icc a b)) (hpos : ∀ y ∈ Icc a b, 0 < r y)
    (hx : x ∈ Icc a b) :
    let s := fun y => Real.sqrt (r y)
    derivWithin s (Icc a b) x = (1/2:ℝ)*derivWithin r (Icc a b) x*(s x)⁻¹ ∧
    iteratedDerivWithin 2 s (Icc a b) x =
      (1/2:ℝ)*iteratedDerivWithin 2 r (Icc a b) x*(s x)⁻¹-
        (1/4:ℝ)*(derivWithin r (Icc a b) x)^2*(s x)⁻¹^3 ∧
    iteratedDerivWithin 3 s (Icc a b) x =
      (1/2:ℝ)*iteratedDerivWithin 3 r (Icc a b) x*(s x)⁻¹-
        (3/4:ℝ)*derivWithin r (Icc a b) x*iteratedDerivWithin 2 r (Icc a b) x*(s x)⁻¹^3+
        (3/8:ℝ)*(derivWithin r (Icc a b) x)^3*(s x)⁻¹^5 := by
  let I := Icc a b
  let s := fun y => Real.sqrt (r y)
  have hI := uniqueDiffOn_Icc hab
  have hs : ContDiffOn ℝ 3 s I := hr.sqrt (fun y hy => (hpos y hy).ne')
  have hspos : 0 < s x := Real.sqrt_pos.mpr (hpos x hx)
  have hsq : EqOn (s*s) r I := by
    intro y hy
    exact Real.mul_self_sqrt (hpos y hy).le
  have hj (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j r I x = ∑ k ∈ Finset.range (j+1),
        j.choose k*iteratedDerivWithin k s I x*iteratedDerivWithin (j-k) s I x := by
    rw [← iteratedDerivWithin_congr hsq hx]
    exact iteratedDerivWithin_mul hx hI ((hs.of_le (by exact_mod_cast hj)) x hx)
      ((hs.of_le (by exact_mod_cast hj)) x hx)
  have h1 := hj 1 (by omega)
  have h2 := hj 2 (by omega)
  have h3 := hj 3 le_rfl
  norm_num [Finset.sum_range_succ,iteratedDerivWithin_one] at h1 h2 h3
  dsimp only
  have he1 : derivWithin s I x = (1/2:ℝ)*derivWithin r I x*(s x)⁻¹ := by
    field_simp [hspos.ne']
    nlinarith only [h1]
  have he2 : iteratedDerivWithin 2 s I x =
      (1/2:ℝ)*iteratedDerivWithin 2 r I x*(s x)⁻¹-
        (1/4:ℝ)*(derivWithin r I x)^2*(s x)⁻¹^3 := by
    rw [he1] at h2
    field_simp [hspos.ne'] at h2 ⊢
    nlinarith only [h2]
  refine ⟨he1,he2,?_⟩
  change iteratedDerivWithin 3 s I x =
    (1/2:ℝ)*iteratedDerivWithin 3 r I x*(s x)⁻¹-
      (3/4:ℝ)*derivWithin r I x*iteratedDerivWithin 2 r I x*(s x)⁻¹^3+
      (3/8:ℝ)*(derivWithin r I x)^3*(s x)⁻¹^5
  rw [he1,he2] at h3
  field_simp [hspos.ne'] at h3 ⊢
  nlinarith only [h3]

end CriticalCollapse.H4Glue
