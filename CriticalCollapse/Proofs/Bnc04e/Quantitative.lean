module

public import CriticalCollapse.Proofs.Bnc04e.Forcing

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Bnc04b Bnc04c Bnc04d

/-- Graph node BNC09-04, : all four
actual geometric one-step operator bounds in the exact source c_theta scale.
The inputs are bounded Borel functions on the punctured quadrant. -/
theorem bnc0904_borel_source_row_norms {uEdge η theta theta0 : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2))
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2) :
    ‖borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)‖ ≤ cornerScale theta/5 ∧
    ‖borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)‖ ≤ 5*cornerScale theta ∧
    ‖borelRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num)‖ ≤ cornerScale theta ∧
    ‖borelRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)‖ ≤ 5*cornerScale theta := by
  have hs := (bnc0904_source_scale h0 hθ hθ0).2.2
  have h23 := bnc0904_borelRow_norm hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)
  have h32 := bnc0904_borelRow_norm hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  have h12 := bnc0904_borelRow_norm hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num)
  have h01 := bnc0904_borelRow_norm hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  norm_num only [one_mul,div_one] at h23 h32 h12 h01
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- Graph node BNC09-04, : exact
block-lower-triangular shape of the genuine geometric characteristic operator. -/
theorem bnc0904_borel_operator_shape {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (Z : (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η)) :
    borelCornerOperator hη g Z =
      ((borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num) Z.1.2,
        borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) Z.1.1),
       (borelRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1.1,
        borelRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) Z.2.1)) := rfl

/-- Graph node BNC09-04, : the actual
loop's one-step norm is at most 5 c_theta on the source sup-norm product. -/
theorem bnc0904_borel_source_loop_norm {uEdge η theta theta0 : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2))
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2) :
    ‖thirdLoop
      (borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
      (borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num))‖ ≤
      5*cornerScale theta := by
  obtain ⟨h23,h32,_,_⟩ := bnc0904_borel_source_row_norms hη g h0 hθ hθ0
  exact bnc0904_loop_norm _ _ (sq_nonneg _) h23 h32


end CriticalCollapse.Bnc04e
