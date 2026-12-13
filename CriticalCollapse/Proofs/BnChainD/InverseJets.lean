module

public import Mathlib

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set

/-- Graph node BNC-07, inverse first and second derivative formulas
: differentiate the actual inverse identity
on the closed area-radius interval. All derivatives, including both
endpoints, are within the indicated source and target intervals;
no inverse-jet identity is assumed as an extra premise. -/
theorem bnc07_inverse_jets {a b H : ℝ} (hab : a < b) (hH : 0 < H)
    {r ξ : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Icc a b))
    (hξ : ContDiffOn ℝ 2 ξ (Icc 0 H))
    (hm : MapsTo ξ (Icc 0 H) (Icc a b))
    (he : ∀ ρ ∈ Icc 0 H, r (ξ ρ)=ρ)
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin r (Icc a b) x) :
    ∀ ρ ∈ Icc 0 H,
      derivWithin ξ (Icc 0 H) ρ = 1/derivWithin r (Icc a b) (ξ ρ) ∧
      iteratedDerivWithin 2 ξ (Icc 0 H) ρ =
        -iteratedDerivWithin 2 r (Icc a b) (ξ ρ)/
          (derivWithin r (Icc a b) (ξ ρ))^3 := by
  have hdu := uniqueDiffOn_Icc hH
  have hdv := uniqueDiffOn_Icc hab
  have hdξ (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) :=
    (hξ.differentiableOn (by norm_num) ρ hρ).hasDerivWithinAt
  have hdr (x : ℝ) (hx : x ∈ Icc a b) :=
    (hr.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hid (ρ : ℝ) (hρ : ρ ∈ Icc 0 H) :
      derivWithin r (Icc a b) (ξ ρ)*derivWithin ξ (Icc 0 H) ρ = 1 := by
    have hcomp := (hdr (ξ ρ) (hm hρ)).comp ρ (hdξ ρ hρ) hm
    have hi := hcomp.congr (fun t ht => (he t ht).symm) (he ρ hρ).symm
    exact (hdu ρ hρ).eq_deriv _ hi (hasDerivWithinAt_id ρ (Icc 0 H))
  intro ρ hρ
  have hne := (hpos (ξ ρ) (hm hρ)).ne'
  have hone : derivWithin ξ (Icc 0 H) ρ = 1/derivWithin r (Icc a b) (ξ ρ) := by
    apply (eq_div_iff hne).mpr
    simpa only [mul_comm] using hid ρ hρ
  refine ⟨hone,?_⟩
  have hdr' := ((hr.derivWithin hdv (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableOn
    one_ne_zero (ξ ρ) (hm hρ)).hasDerivWithinAt
  have hdξ' := ((hξ.derivWithin hdu (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableOn
    one_ne_zero ρ hρ).hasDerivWithinAt
  have hcomp := hdr'.comp ρ (hdξ ρ hρ) hm
  have hprod := hcomp.mul (hdξ' : HasDerivWithinAt (derivWithin ξ (Icc 0 H))
    (derivWithin (derivWithin ξ (Icc 0 H)) (Icc 0 H) ρ) (Icc 0 H) ρ)
  have hconst := hprod.congr (fun t ht => (hid t ht).symm) (hid ρ hρ).symm
  have heq := (hdu ρ hρ).eq_deriv _ hconst (hasDerivWithinAt_const ρ (Icc 0 H) (1:ℝ))
  have htwoξ : derivWithin (derivWithin ξ (Icc 0 H)) (Icc 0 H) ρ =
      iteratedDerivWithin 2 ξ (Icc 0 H) ρ := by simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
  have htwor : derivWithin (derivWithin r (Icc a b)) (Icc a b) (ξ ρ) =
      iteratedDerivWithin 2 r (Icc a b) (ξ ρ) := by simp only [iteratedDerivWithin_succ, iteratedDerivWithin_zero]
  simp only [Function.comp_apply] at heq
  rw [htwoξ,htwor,hone] at heq
  apply (eq_div_iff (pow_ne_zero _ hne)).mpr
  field_simp [hne] at heq
  nlinarith only [heq]

end CriticalCollapse.BnChainD
