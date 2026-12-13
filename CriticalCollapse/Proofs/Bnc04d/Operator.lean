module

public import CriticalCollapse.Proofs.Bnc04d.LoopSquared
public import CriticalCollapse.Proofs.Bnc04d.Quantitative

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Bnc04b Bnc04c

/-- Graph node BNC09-04, : the square
of the actual geometric loop has the sharp common rho^4 bound. -/
theorem bnc0904_geometric_loop_square {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) :
    ‖thirdLoop
      (geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
      (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)) ^ 2‖ ≤
      max (0.367:ℝ) 0.396*(M/m)^4 := by
  have h23 := bnc0904_geometric_composition23_norm hη g
  have h32 := bnc0904_geometric_composition32_norm hη g
  apply (bnc0904_loop_square_norm _ _).trans
  apply max_le
  · exact h23.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (bnc0904_slope_ratio_nonneg hη g) 4))
  · exact h32.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (bnc0904_slope_ratio_nonneg hη g) 4))

/-- Graph node BNC09-04, : the quantitative
operator clause for the CONSTRUCTED geometric kernels. The inverse constant
is 4+17c+20c^2+50c^3, depending only on c=c_theta. Every bounded forcing has
one bounded fixed point, independent of any identification with a scalar jet. -/
theorem bnc0904_quantitative_operator {uEdge η theta theta0 : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2))
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2)
    (hsmall : (0.40:ℝ)*((1+theta0)/(1-theta0))^4 ≤ 1/2) :
    let c := cornerScale theta
    let A := cornerOperator hη g
    (‖thirdLoop
      (geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
      (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)) ^ 2‖ ≤
      max (0.367:ℝ) 0.396*c^2) ∧
    max (0.367:ℝ) 0.396*c^2 ≤ 1/2 ∧
    IsUnit (1-A) ∧
    ‖Ring.inverse (1-A)‖ ≤ 4+17*c+20*c^2+50*c^3 ∧
    ∀ b : (QuadrantFields uEdge η × QuadrantFields uEdge η) ×
        (QuadrantFields uEdge η × QuadrantFields uEdge η),
      ∃! Z, Z=A Z+b ∧ Z=Ring.inverse (1-A) b ∧
        ‖Z‖ ≤ (4+17*c+20*c^2+50*c^3)*‖b‖ := by
  let A23 := geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)
  let A32 := geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  let C := geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num)
  let D := geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  have hratio : ((1+theta)/2)/((1-theta)/2)=(1+theta)/(1-theta) := by field_simp
  have he : (((1+theta)/2)/((1-theta)/2))^4=(cornerScale theta)^2 := by
    rw [hratio,cornerScale]
    ring
  have hsq : ‖thirdLoop A23 A32 ^ 2‖ ≤ max (0.367:ℝ) 0.396*(cornerScale theta)^2 := by
    simpa only [he] using bnc0904_geometric_loop_square hη g
  have ht := bnc0904_source_threshold h0 hθ hθ0 hsmall
  obtain ⟨h23,h32,hC,hD⟩ := bnc0904_source_row_norms hη g h0 hθ hθ0
  have htwo : ‖thirdLoop A23 A32 ^ 2‖ ≤ 1/2 := hsq.trans ht
  obtain ⟨hu,hR⟩ := bnc0904_block_resolvent_norm_of_bounds A23 A32 C D h23 h32 htwo hC hD
  dsimp only
  refine ⟨hsq,ht,hu,?_,?_⟩
  · simpa only [cornerOperator,A23,A32,C,D,bnc0904_resolventBound_polynomial] using hR
  · intro b
    simpa only [cornerOperator,A23,A32,C,D,bnc0904_resolventBound_polynomial] using
      bnc0904_block_affine_of_bounds A23 A32 C D h23 h32 htwo hC hD b

end CriticalCollapse.Bnc04d
