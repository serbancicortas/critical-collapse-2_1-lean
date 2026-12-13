module

public import CriticalCollapse.Proofs.Remainder.ChartWeights
public import CriticalCollapse.Proofs.Remainder.ExteriorIdentities

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-D2, EXTE-CLOSE §5.1: the first lapse-jet source has
weight beta-1-eta. This bounds every term of the corrected lapse
difference identity, including the positive epsilon correction. -/
theorem exterior_lapse_source_weight {x β α η ε S D O Λ uE du f df u d : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (hα : α ≤ 2) (hη : 0 ≤ η)
    (hε : ε ∈ Icc 0 1) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (huE : |uE| ≤ S*x^(-1:ℝ)) (hdu : |du| ≤ D*ε*x^(1-α-η))
    (hf : |f| ≤ S*x^β) (hdf : |df| ≤ D*ε*x^(β-η))
    (hu : |u| ≤ S*x^(-1:ℝ)) (hO : |O| ≤ D*ε*x^(β-1-η))
    (he : 2*d = -2*(uE*df+(1-ε)*du*f)+2*ε*(2-ε)*u*f+Λ*O) :
    |d| ≤ (2*S*D+2*S^2+|Λ| *D/2)*ε*x^(β-1-η) := by
  have hε0 : 0 ≤ ε := hε.1
  have ht : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hε.2])]; linarith only [hε.1]
  have hc : |ε*(2-ε)| ≤ 2*ε := by
    rw [abs_of_nonneg (by nlinarith only [hε.1,hε.2] : 0 ≤ ε*(2-ε))]
    nlinarith only [sq_nonneg ε]
  have t1 : |uE*df| ≤ S*D*ε*x^(β-1-η) := by
    convert weighted_mul hx hS (mul_nonneg hD hε.1) huE hdf using 1 <;> congr 1 <;> ring
  have hdu' : |(1-ε)*du| ≤ D*ε*x^(1-α-η) := by
    rw [abs_mul]
    exact (mul_le_mul ht hdu (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have t2a := weighted_mul hx (mul_nonneg hD hε.1) hS hdu' hf
  have t2 : |(1-ε)*du*f| ≤ S*D*ε*x^(β-1-η) := by
    apply t2a.trans
    have H := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1
        (show β-1-η ≤ (1-α-η)+β by linarith only [hα]))
      (show 0 ≤ D*ε*S by positivity)
    convert H using 1 <;> ring
  have t3a := weighted_mul hx hS hS hu hf
  have t3 : |ε*(2-ε)*u*f| ≤ 2*S^2*ε*x^(β-1-η) := by
    have H : |ε*(2-ε)*(u*f)| ≤ (2*ε)*(S*S*x^((-1:ℝ)+β)) := by
      rw [abs_mul]
      exact mul_le_mul hc t3a (abs_nonneg _) (by positivity)
    have HP := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx hx1
        (show β-1-η ≤ (-1:ℝ)+β by linarith only [hη]))
      (show 0 ≤ 2*S^2*ε by positivity)
    calc
      _ = |ε*(2-ε)*(u*f)| := by congr 1; ring
      _ ≤ (2*ε)*(S*S*x^((-1:ℝ)+β)) := H
      _ ≤ 2*S^2*ε*x^(β-1-η) := by convert HP using 1 <;> ring
  have t4 : |Λ*O| ≤ |Λ| *D*ε*x^(β-1-η) := by
    rw [abs_mul]
    convert mul_le_mul_of_nonneg_left hO (abs_nonneg Λ) using 1 <;> ring
  have H : |2*d| ≤ 2*(|uE*df|+|(1-ε)*du*f|)+2*|ε*(2-ε)*u*f|+|Λ*O| := by
    rw [he]
    calc
      _ ≤ |-2*(uE*df+(1-ε)*du*f)+2*ε*(2-ε)*u*f|+|Λ*O| := abs_add_le _ _
      _ ≤ |-2*(uE*df+(1-ε)*du*f)|+|2*ε*(2-ε)*u*f|+|Λ*O| := by
        gcongr; exact abs_add_le _ _
      _ ≤ 2*(|uE*df|+|(1-ε)*du*f|)+2*|ε*(2-ε)*u*f|+|Λ*O| := by
        rw [show 2*ε*(2-ε)*u*f = 2*(ε*(2-ε)*u*f) by ring]
        norm_num only [abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        have HH := abs_add_le (uE*df) ((1-ε)*du*f)
        simp only [abs_mul] at HH
        linarith only [HH]
  norm_num only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at H
  simp only [abs_mul] at t1 t2 t3 t4
  nlinarith only [H,t1,t2,t3,t4]

/-- EXT-D2, EXTE-CLOSE §5.1: transport any positive-power jet
backward from the actual incoming edge. Derivatives are within the
closed source interval. Endpoint smallness is used with its exact
epsilon factor, and the coefficient is independent of both endpoints. -/
theorem exterior_jet_transport {a b A η ε E B C : ℝ} {f df : ℝ → ℝ}
    (_hab : a < b) (hb : b < 0) (hA : 0 ≤ A-1-η)
    (hε : 0 ≤ ε) (hE : 0 ≤ E) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsmall : |b|^η ≤ E*ε)
    (hderiv : ∀ u ∈ Icc a b, HasDerivWithinAt f (df u) (Icc a b) u)
    (hsource : ∀ u ∈ Icc a b, |df u| ≤ C*ε*|u|^(A-1-η))
    (hedge : |f b| ≤ B*|b|^A) :
    ∀ u ∈ Icc a b, |f u| ≤ (B*E+C)*ε*|u|^(A-η) := by
  intro u hu
  have hx : 0 < |u| := abs_pos.mpr (hu.2.trans_lt hb).ne
  have hb0 : 0 < |b| := abs_pos.mpr hb.ne
  have hbu : |b| ≤ |u| := by rw [abs_of_neg hb,abs_of_neg (hu.2.trans_lt hb)]; linarith only [hu.2]
  have hpow : |b|^(A-η) ≤ |u|^(A-η) :=
    Real.rpow_le_rpow hb0.le hbu (by linarith only [hA])
  have hBoundary : |f b| ≤ B*E*ε*|u|^(A-η) := by
    calc
      _ ≤ B*|b|^A := hedge
      _ = B*(|b|^η*|b|^(A-η)) := by rw [← Real.rpow_add hb0]; congr 2; ring
      _ ≤ B*((E*ε)*|u|^(A-η)) := by gcongr
      _ = _ := by ring
  have hD : ∀ z ∈ Icc u b, HasDerivWithinAt f (df z) (Icc u b) z := by
    intro z hz
    exact (hderiv z ⟨hu.1.trans hz.1,hz.2⟩).mono (Icc_subset_Icc hu.1 le_rfl)
  have hBound : ∀ z ∈ Ico u b, ‖df z‖ ≤ C*ε*|u|^(A-1-η) := by
    intro z hz
    have hz0 : z < 0 := hz.2.trans hb
    have hzu : |z| ≤ |u| := by rw [abs_of_neg hz0,abs_of_neg (hu.2.trans_lt hb)]; linarith only [hz.1]
    exact (hsource z ⟨hu.1.trans hz.1,hz.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzu hA) (mul_nonneg hC hε))
  have H := norm_image_sub_le_of_norm_deriv_le_segment' hD hBound b ⟨hu.2,le_rfl⟩
  rw [Real.norm_eq_abs,abs_sub_comm] at H
  have hlen : b-u ≤ |u| := by rw [abs_of_neg (hu.2.trans_lt hb)]; linarith only [hb]
  have hp : |u|^(A-1-η)*|u| = |u|^(A-η) := by
    calc
      _ = |u|^(A-1-η)*|u|^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
  have hMove : |f u-f b| ≤ C*ε*|u|^(A-η) := by
    calc
      _ ≤ (C*ε*|u|^(A-1-η))*(b-u) := H
      _ ≤ (C*ε*|u|^(A-1-η))*|u| := by gcongr
      _ = _ := by rw [mul_assoc,hp]
  have htri := abs_add_le (f u-f b) (f b)
  rw [sub_add_cancel] at htri
  nlinarith only [htri,hMove,hBoundary]

end CriticalCollapse.Remainder
