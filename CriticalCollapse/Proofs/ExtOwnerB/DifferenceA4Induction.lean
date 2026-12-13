module

public import CriticalCollapse.Proofs.ExtOwnerB.DifferenceSmallness

@[expose] public section
namespace CriticalCollapse.ExtOwnerB

/-- Graph node P5IMP-DA4, finite induction step (P51-P52-IMPROVE
section 4.1): a uniform geometric coefficient closes the triangular
outgoing-energy recurrence at every order. No analytic estimate is
assumed here beyond the displayed numerical recurrence. -/
theorem difference_a4_induction_step {E C L F A H : ℝ} {i k : ℕ}
    (hE : 0 ≤ E) (hC : 0 ≤ C) (hA : 0 ≤ A) (hi : i ≤ k)
    (hH : let R := 1+E*(C+1+2*F^2+8*(k:ℝ)^2*((2:ℝ)^k)^2*L^2)
      H ≤ E*(C*A+A+(2*F^2+4*(i:ℝ)^2*((2:ℝ)^k)^2*L^2*(R^i+1))*A)) :
    let R := 1+E*(C+1+2*F^2+8*(k:ℝ)^2*((2:ℝ)^k)^2*L^2)
    H ≤ R^(i+1)*A := by
  let B := C+1+2*F^2
  let P := 4*(k:ℝ)^2*((2:ℝ)^k)^2*L^2
  let R := 1+E*(B+2*P)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hR : 1 ≤ R := by dsimp [R]; linarith [mul_nonneg hE (show 0 ≤ B+2*P by positivity)]
  have hRi : 1 ≤ R^i := one_le_pow₀ hR
  have hcoef : 4*(i:ℝ)^2*((2:ℝ)^k)^2*L^2 ≤ P := by
    dsimp only [P]
    gcongr
  have hRp : R = 1+E*(C+1+2*F^2+8*(k:ℝ)^2*((2:ℝ)^k)^2*L^2) := by dsimp [R,B,P]; ring
  rw [← hRp] at hH ⊢
  have hp := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ R^i+1 by positivity)
  have hb := mul_le_mul_of_nonneg_left hRi hB
  have hpp := mul_le_mul_of_nonneg_left (by linarith : R^i+1 ≤ 2*R^i) hP
  have hc : C+1+2*F^2+4*(i:ℝ)^2*((2:ℝ)^k)^2*L^2*(R^i+1) ≤ (B+2*P)*R^i := by
    dsimp only [B] at hb
    nlinarith
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hA) hE
  have he : E*((B+2*P)*R^i*A) ≤ R^(i+1)*A := by
    rw [pow_succ]
    have hh := mul_le_mul_of_nonneg_right (show E*(B+2*P) ≤ R by dsimp [R]; linarith)
      (show 0 ≤ R^i*A by positivity)
    nlinarith
  exact hH.trans (by nlinarith [hh,he])

end CriticalCollapse.ExtOwnerB
