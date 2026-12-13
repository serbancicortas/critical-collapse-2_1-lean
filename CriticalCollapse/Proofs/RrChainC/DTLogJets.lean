module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.1, source L.1013):
three within-domain logarithmic jets, retaining every quotient term.
The positivity premise is the source positivity of the logarithm argument. -/
theorem strip2Dt_logarithmicJets {S : Set ℝ} {f : ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ 3 f S)
    (hp : ∀ x ∈ S, 0 < f x) :
    ∀ x ∈ S,
      derivWithin (fun y => Real.log (f y)) S x = derivWithin f S x/f x ∧
      derivWithin (derivWithin (fun y => Real.log (f y)) S) S x =
        derivWithin (derivWithin f S) S x/f x-(derivWithin f S x)^2/(f x)^2 ∧
      derivWithin (derivWithin (derivWithin (fun y => Real.log (f y)) S) S) S x =
        derivWithin (derivWithin (derivWithin f S) S) S x/f x-
        3*derivWithin f S x*derivWithin (derivWithin f S) S x/(f x)^2+
        2*(derivWithin f S x)^3/(f x)^3 := by
  have hf1 : ContDiffOn ℝ 2 (derivWithin f S) S := hf.derivWithin hS (by norm_num)
  have hf2 : ContDiffOn ℝ 1 (derivWithin (derivWithin f S) S) S := hf1.derivWithin hS (by norm_num)
  have e1 : EqOn (derivWithin (fun y => Real.log (f y)) S)
      (fun y => derivWithin f S y/f y) S := by
    intro x hx
    exact (((hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt).log
      (hp x hx).ne').derivWithin (hS x hx)
  have e2 : EqOn (derivWithin (derivWithin (fun y => Real.log (f y)) S) S)
      (fun y => derivWithin (derivWithin f S) S y/f y-(derivWithin f S y)^2/(f y)^2) S := by
    intro x hx
    rw [derivWithin_congr e1 (e1 hx)]
    have H := ((hf1.differentiableOn (by norm_num) x hx).hasDerivWithinAt.div
      (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt (hp x hx).ne').derivWithin (hS x hx)
    convert H using 1
    field_simp [(hp x hx).ne']
  intro x hx
  refine ⟨e1 hx,e2 hx,?_⟩
  rw [derivWithin_congr e2 (e2 hx)]
  have d0 := (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have d1 := (hf1.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have d2 := (hf2.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have H := ((d2.div d0 (hp x hx).ne').sub ((d1.pow 2).div (d0.pow 2) (pow_ne_zero 2 (hp x hx).ne'))).derivWithin (hS x hx)
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at H
  convert H using 1
  field_simp [(hp x hx).ne']
  ring

end CriticalCollapse.RrChainC
