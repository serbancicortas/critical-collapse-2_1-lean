module

public import CriticalCollapse.Proofs.Bnc04e.Composition
public import CriticalCollapse.Proofs.Bnc04e.Quantitative

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Bnc04b Bnc04c Bnc04d

/-- Graph node BNC09-04, : the square
of the actual geometric loop has the sharp common rho^4 bound. -/
theorem bnc0904_borel_loop_square {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) :
    ‖thirdLoop
      (borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
      (borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)) ^ 2‖ ≤
      max (0.367:ℝ) 0.396*(M/m)^4 := by
  have h23 := bnc0904_borel_composition23_norm hη g
  have h32 := bnc0904_borel_composition32_norm hη g
  apply (bnc0904_loop_square_norm _ _).trans
  apply max_le
  · exact h23.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (bnc0904_slope_ratio_nonneg hη g) 4))
  · exact h32.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (bnc0904_slope_ratio_nonneg hη g) 4))

/-- Graph node BNC09-04, : the sharp
Borel loop estimate in the exact c_theta scale. -/
theorem bnc0904_borel_source_loop_square {uEdge η theta : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2)) :
    ‖thirdLoop
      (borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
      (borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)) ^ 2‖ ≤ max (0.367:ℝ) 0.396*(cornerScale theta)^2 := by
  have he : (((1+theta)/2)/((1-theta)/2))^4=(cornerScale theta)^2 := by
    rw [show ((1+theta)/2)/((1-theta)/2)=(1+theta)/(1-theta) by field_simp,cornerScale]
    ring
  simpa only [he] using bnc0904_borel_loop_square hη g

/-- Graph node BNC09-04, : invertibility
and the source polynomial bound on the Borel carrier. -/
theorem bnc0904_borel_resolvent {uEdge η theta theta0 : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2))
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2)
    (hsmall : (0.40:ℝ)*((1+theta0)/(1-theta0))^4 ≤ 1/2) :
    IsUnit (1-borelCornerOperator hη g) ∧
    ‖Ring.inverse (1-borelCornerOperator hη g)‖ ≤
      4+17*cornerScale theta+20*(cornerScale theta)^2+50*(cornerScale theta)^3 := by
  let P := borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)
  let Q := borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  let C := borelRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num)
  let D := borelRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  obtain ⟨hP,hQ,hC,hD⟩ := bnc0904_borel_source_row_norms hη g h0 hθ hθ0
  have htwo : ‖thirdLoop P Q ^ 2‖ ≤ 1/2 :=
    (bnc0904_borel_source_loop_square hη g).trans (bnc0904_source_threshold h0 hθ hθ0 hsmall)
  have hR := bnc0904_block_resolvent_norm_of_bounds P Q C D hP hQ htwo hC hD
  exact ⟨hR.1,(hR.2.trans_eq (bnc0904_resolventBound_polynomial _))⟩

/-- Graph node BNC09-04, : every Borel
forcing has a bounded resolvent solution, with its explicit norm estimate. -/
theorem bnc0904_borel_affine_solution {uEdge η theta theta0 : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2))
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2)
    (hsmall : (0.40:ℝ)*((1+theta0)/(1-theta0))^4 ≤ 1/2)
    (b : (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
        (QuadrantBorel uEdge η × QuadrantBorel uEdge η)) :
    ∃! Z, Z=borelCornerOperator hη g Z+b ∧
      Z=Ring.inverse (1-borelCornerOperator hη g) b ∧
      ‖Z‖ ≤ (4+17*cornerScale theta+20*(cornerScale theta)^2+50*(cornerScale theta)^3)*‖b‖ := by
  let P := borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)
  let Q := borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  let C := borelRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num)
  let D := borelRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  obtain ⟨hP,hQ,hC,hD⟩ := bnc0904_borel_source_row_norms hη g h0 hθ hθ0
  have htwo : ‖thirdLoop P Q ^ 2‖ ≤ 1/2 :=
    (bnc0904_borel_source_loop_square hη g).trans (bnc0904_source_threshold h0 hθ hθ0 hsmall)
  have hb := bnc0904_block_affine_of_bounds P Q C D hP hQ htwo hC hD b
  have he : thirdBlock (thirdLoop P Q) C D = borelCornerOperator hη g := rfl
  rw [he,bnc0904_resolventBound_polynomial] at hb
  exact hb

/-- Graph node BNC09-04, : the complete
quantitative ordinary-integral operator clause with the polynomial depending
only on c_theta, independently of scalar regularity. -/
theorem bnc0904_borel_quantitative_operator {uEdge η theta theta0 : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2))
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2)
    (hsmall : (0.40:ℝ)*((1+theta0)/(1-theta0))^4 ≤ 1/2) :
    let c := cornerScale theta
    let A := borelCornerOperator hη g
    (‖thirdLoop
      (borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
      (borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)) ^ 2‖ ≤ max (0.367:ℝ) 0.396*c^2) ∧
    max (0.367:ℝ) 0.396*c^2 ≤ 1/2 ∧ IsUnit (1-A) ∧
    ‖Ring.inverse (1-A)‖ ≤ 4+17*c+20*c^2+50*c^3 ∧
    ∀ b : (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
        (QuadrantBorel uEdge η × QuadrantBorel uEdge η), ∃! Z, Z=A Z+b ∧ Z=Ring.inverse (1-A) b ∧
      ‖Z‖ ≤ (4+17*c+20*c^2+50*c^3)*‖b‖ := by
  have hR := bnc0904_borel_resolvent hη g h0 hθ hθ0 hsmall
  exact ⟨bnc0904_borel_source_loop_square hη g,bnc0904_source_threshold h0 hθ hθ0 hsmall,
    hR.1,hR.2,bnc0904_borel_affine_solution hη g h0 hθ hθ0 hsmall⟩

/-- Graph node BNC09-04, : a two-sided
resolvent makes the affine fixed point unique among all solutions. -/
theorem bnc0904_affine_unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F →L[ℝ] F) (hu : IsUnit (1-A)) (b Z W : F)
    (hZ : Z=A Z+b) (hW : W=A W+b) : W=Z := by
  have hw : W-A W=b := sub_eq_iff_eq_add.mpr (hW.trans (add_comm _ _))
  have hz : Z-A Z=b := sub_eq_iff_eq_add.mpr (hZ.trans (add_comm _ _))
  have hi := Ring.inverse_mul_cancel (1-A) hu
  have hleft (v : F) : Ring.inverse (1-A) ((1-A) v)=v :=
    congrArg (fun T : F →L[ℝ] F => T v) hi
  rw [← hleft W,← hleft Z]
  change Ring.inverse (1-A) (W-A W)=Ring.inverse (1-A) (Z-A Z)
  rw [hw,hz]

/-- Graph node BNC09-04, : uniqueness
holds among all bounded Borel fixed points. -/
theorem bnc0904_borel_unique_fixedPoint {uEdge η theta theta0 : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ}
    (g : CornerGeometry uEdge η r ((1-theta)/2) ((1+theta)/2))
    (h0 : 0 ≤ theta) (hθ : theta ≤ theta0) (hθ0 : theta0 < 1/2)
    (hsmall : (0.40:ℝ)*((1+theta0)/(1-theta0))^4 ≤ 1/2)
    (b : (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
        (QuadrantBorel uEdge η × QuadrantBorel uEdge η)) : ∃! Z, Z=borelCornerOperator hη g Z+b := by
  obtain ⟨Z,hZ,_⟩ := bnc0904_borel_affine_solution hη g h0 hθ hθ0 hsmall b
  exact ⟨Z,hZ.1,fun W hW => bnc0904_affine_unique _
    (bnc0904_borel_resolvent hη g h0 hθ hθ0 hsmall).1 b Z W hZ.1 hW⟩

end CriticalCollapse.Bnc04e
