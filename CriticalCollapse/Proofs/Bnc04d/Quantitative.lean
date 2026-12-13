module

public import CriticalCollapse.Proofs.Bnc04d.Forcing
public import CriticalCollapse.Proofs.Bnc04d.Scale

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Bnc04b Bnc04c

/-- Graph node BNC09-04, : the exact
source theta geometry gives the minimal unfrozen common-slope carrier. -/
theorem bnc0904_source_geometry {uEdge η theta theta0 : ℝ}
    {r : ℝ × ℝ → ℝ} (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2)
    (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge η)) (hr0 : r (uEdge,uEdge)=0)
    (hs : ∀ p ∈ bncQuadrant uEdge η,
      (1-theta)/2 ≤ -partialU (bncQuadrant uEdge η) r p ∧
      -partialU (bncQuadrant uEdge η) r p ≤ (1+theta)/2 ∧
      (1-theta)/2 ≤ partialV (bncQuadrant uEdge η) r p ∧
      partialV (bncQuadrant uEdge η) r p ≤ (1+theta)/2) :
    CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2) :=
  ⟨hr,hr0,(bnc0904_source_scale h0 hθ hθ0).1,hs⟩

/-- Graph node BNC09-04, : all four
actual geometric one-step operator bounds in the exact source c_theta scale.
The bounded input functions need not be measurable or continuous. -/
theorem bnc0904_source_row_norms {uEdge η theta theta0 : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2))
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2) :
    ‖geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)‖ ≤ cornerScale theta/5 ∧
    ‖geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)‖ ≤ 5*cornerScale theta ∧
    ‖geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num)‖ ≤ cornerScale theta ∧
    ‖geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)‖ ≤ 5*cornerScale theta := by
  have hs := (bnc0904_source_scale h0 hθ hθ0).2.2
  have h23 := bnc0904_geometricRow_norm hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)
  have h32 := bnc0904_geometricRow_norm hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  have h12 := bnc0904_geometricRow_norm hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num)
  have h01 := bnc0904_geometricRow_norm hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  norm_num only [one_mul,div_one] at h23 h32 h12 h01
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- Graph node BNC09-04, : exact
block-lower-triangular shape of the genuine geometric characteristic operator. -/
theorem bnc0904_cornerOperator_shape {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (Z : (QuadrantFields uEdge η × QuadrantFields uEdge η) ×
      (QuadrantFields uEdge η × QuadrantFields uEdge η)) :
    cornerOperator hη g Z =
      ((geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num) Z.1.2,
        geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) Z.1.1),
       (geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1.1,
        geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) Z.2.1)) := rfl

/-- Graph node BNC09-04, : the actual
loop's one-step norm is at most 5 c_theta on the source sup-norm product. -/
theorem bnc0904_source_loop_norm {uEdge η theta theta0 : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2))
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2) :
    ‖thirdLoop
      (geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
      (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num))‖ ≤
      5*cornerScale theta := by
  obtain ⟨h23,h32,_,_⟩ := bnc0904_source_row_norms hη g h0 hθ hθ0
  exact bnc0904_loop_norm _ _ (sq_nonneg _) h23 h32

end CriticalCollapse.Bnc04d
