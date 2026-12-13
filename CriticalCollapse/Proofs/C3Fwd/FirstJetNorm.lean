module

public import CriticalCollapse.Proofs.Calc.PartialCalc

/- The first-order argument from Prio15 is reproduced here so this development
   can use it directly. -/

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-CONV, analytic first-order step
: two coordinate derivative rates control the
actual joint first Frechet derivative, using the product norm. -/
theorem p53gConv_firstDerivative_difference_bound
    (D : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ‖fderivWithin ℝ f D p-fderivWithin ℝ g D p‖ ≤
      |partialU D f p-partialU D g p|+|partialV D f p-partialV D g p| := by
  rw [Calc.fderivWithin_eq_partials D f p,Calc.fderivWithin_eq_partials D g p]
  have he : partialU D f p • ContinuousLinearMap.fst ℝ ℝ ℝ+
      partialV D f p • ContinuousLinearMap.snd ℝ ℝ ℝ-
      (partialU D g p • ContinuousLinearMap.fst ℝ ℝ ℝ+
      partialV D g p • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (partialU D f p-partialU D g p) • ContinuousLinearMap.fst ℝ ℝ ℝ+
      (partialV D f p-partialV D g p) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    module
  rw [he]
  exact (norm_add_le _ _).trans_eq (by simp only [norm_smul,Real.norm_eq_abs,
    ContinuousLinearMap.norm_fst,ContinuousLinearMap.norm_snd,mul_one])

end CriticalCollapse.C3Fwd
