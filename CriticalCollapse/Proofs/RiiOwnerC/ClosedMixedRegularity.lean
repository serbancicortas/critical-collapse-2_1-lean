module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Calc

/-- Mixed regularity clause of the frozen Region II owner (paper wave equations):
on a positive-radius C3 solution the scalar and logarithmic-lapse mixed
derivatives are C2, and the mixed radius derivative is C3, including every
within-domain boundary point. -/
theorem solution_mixed_regularity {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {O r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ D O r φ)
    (hrpos : ∀ p ∈ D, 0 < r p) :
    ContDiffOn ℝ 2 (partialU D (partialV D φ)) D ∧
    ContDiffOn ℝ 2 (partialU D (partialV D (fun p => Real.log (O p)))) D ∧
    ContDiffOn ℝ 3 (partialU D (partialV D r)) D := by
  have hO : ContDiffOn ℝ 3 O D := hSol.2.2.1
  have hr : ContDiffOn ℝ 4 r D := hSol.2.2.2.1
  have hφ : ContDiffOn ℝ 3 φ D := hSol.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hO2 : ContDiffOn ℝ 2 O D := hO.of_le (by norm_num)
  have hru : ContDiffOn ℝ 2 (partialU D r) D :=
    (contDiffOn_partialU hSol.2.1 hr).of_le (by norm_num)
  have hrv : ContDiffOn ℝ 2 (partialV D r) D :=
    (contDiffOn_partialV hSol.2.1 hr).of_le (by norm_num)
  have hφu : ContDiffOn ℝ 2 (partialU D φ) D := contDiffOn_partialU hSol.2.1 hφ
  have hφv : ContDiffOn ℝ 2 (partialV D φ) D := contDiffOn_partialV hSol.2.1 hφ
  have hφuv : ContDiffOn ℝ 2
      (fun p => (-(partialU D r p * partialV D φ p) -
        partialV D r p * partialU D φ p) / (2 * r p)) D :=
    ((hru.mul hφv).neg.sub (hrv.mul hφu)).div
      (contDiffOn_const.mul hr2) (by
        intro p hp
        exact (mul_pos (by norm_num) (hrpos p hp)).ne')
  have hOuv : ContDiffOn ℝ 2
      (fun p => (Λ / 2) * O p - partialU D φ p * partialV D φ p) D :=
    (contDiffOn_const.mul hO2).sub (hφu.mul hφv)
  have hruv : ContDiffOn ℝ 3 (fun p => (Λ / 2) * O p * r p) D :=
    (contDiffOn_const.mul hO).mul (hr.of_le (by norm_num))
  refine ⟨hφuv.congr ?_, hOuv.congr ?_, hruv.congr ?_⟩
  · intro p hp
    have H := (hSol.2.2.2.2.2.2 p hp).1
    exact (eq_div_iff (mul_pos (by norm_num) (hrpos p hp)).ne').mpr (by
      nlinarith only [H])
  · intro p hp
    have H := (hSol.2.2.2.2.2.2 p hp).2.2.1
    linarith only [H]
  · intro p hp
    have H := (hSol.2.2.2.2.2.2 p hp).2.1
    linarith only [H]

end CriticalCollapse.RiiOwnerC
