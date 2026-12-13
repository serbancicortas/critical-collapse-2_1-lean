module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdScalarBulkWeights
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdAlgebra
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarThirdWave

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set DoubleNull RiiOwnerC

/-- RR-64-B2, RR-64-B-C23 §5.2. The actual twice-commuted scalar
source in the corrected chart admits a three-monomial majorant throughout
a closed side. The outgoing radius rows are normalized with one
matching-power inequality, so the proof applies at real perturbed index. -/
theorem firstStrip_thirdScalarBulkRows {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ X W T a m K C : ℝ} {p : ℝ × ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hcl : D ⊆ closure (interior D))
    (hr : ∀ q ∈ D, 0 < r q) (hp : p ∈ D)
    (hX : 0 < X) (hX₁ : X ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hT : 0 < T) (hTX : T ≤ X) (ha : 0 ≤ a) (hm : 2 ≤ m)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hCurve : W^m*T^(-1:ℝ) ≤ K)
    (hrlo : X/4 ≤ r p) :
    let U := partialU D
    let V := partialV D
    let B := max 32 (C*(1+K))
    let k := max 1 (Real.sqrt K)
    |V r p| ≤ C*(X^(a+2)+W^(2*m-1)) →
    |V (V r) p| ≤ C*(X^(2*a+3)+X^(a+2)*(W^(m-1)*T^(-(1/2):ℝ))+W^(2*m-2)) →
    |V (V (V r)) p| ≤ C*(X^(3*a+4)+X^(a+2)*(W^(m-2)*T^(-(1/2):ℝ))+W^(2*m-3)) →
    |U φ p| ≤ C*X^(-1:ℝ) →
    |U (V φ) p| ≤ C*(X^a+W^(m-1)*X^(-(3/2):ℝ)) →
    |U (V (V φ)) p| ≤ C*(X^(2*a+1)+W^(m-2)*X^(-(3/2):ℝ)) →
    |V (V (fun q => (1/2:ℝ)*(r q)^(-1/2:ℝ)*V r q*U φ q)) p| ≤
      B^5*(8*k+6*(3+k)+1)*
        (X^(3*a+5/2)+W^(m-2)*T^(-(1/2):ℝ)*X^(a+1/2)+W^(2*m-3)*X^(-(3/2):ℝ)) := by
  intro U V B k hR₁ hR₂ hR₃ hP₀ hP₁ hP₂
  let x := X^(a+1)
  let y := W^(m-1)*X^(-(1/2):ℝ)
  let z := W^(m-2)*X^(-(1/2):ℝ)
  let Q := W^(m-2)*T^(-(1/2):ℝ)
  let E := x^3+x*Q+y*z
  let S := x+y
  let J := x^2+x*Q+z
  let i := X^(-1:ℝ)
  let j := X^(-1/2:ℝ)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hE : 0 ≤ E := by dsimp [E,x,y,z,Q]; positivity
  have hS : 0 ≤ S := by dsimp [S,x,y]; positivity
  have hJ : 0 ≤ J := by dsimp [J,x,z,Q]; positivity
  have hi : 0 ≤ i := by dsimp [i]; positivity
  have hj : 0 ≤ j := by dsimp [j]; positivity
  obtain ⟨hx₁,hyz,hzQ,hyk,hMQ,hWy,hWz⟩ :=
    firstStrip_thirdScalarNormalizedWeights hX hX₁ hW hW₁ hT hTX ha hm hCurve
  have hBound := firstStrip_thirdScalarBulkProducts hx hx₁ hy hyz hzQ
    (hyk.trans (le_max_right _ _ : Real.sqrt K ≤ k)) (le_max_left _ _ : 1 ≤ k)
  have hB : 1 ≤ B := (by norm_num : (1:ℝ) ≤ 32).trans (le_max_left _ _)
  have hCB : C ≤ B := (le_mul_of_one_le_right (by linarith) (by linarith : 1 ≤ 1+K))
    |>.trans (le_max_right _ _)
  have hCurve' : W^m ≤ K*X := by
    rw [Real.rpow_neg_one,← div_eq_mul_inv] at hCurve
    exact ((div_le_iff₀ hT).mp hCurve).trans (mul_le_mul_of_nonneg_left hTX hK)
  have hR₁' : |V r p| ≤ B*(X*S) := by
    have H : W^(2*m-1) ≤ K*X*y := by
      rw [show 2*m-1=m+(m-1) by ring,Real.rpow_add hW]
      exact mul_le_mul hCurve' hWy (by positivity) (by positivity)
    have he : X*x = X^(a+2) := by dsimp [x]; nth_rw 1 [← Real.rpow_one X]
                                  rw [← Real.rpow_add hX]; ring_nf
    rw [← he] at hR₁
    have H' := add_le_add (le_refl (X*x)) H
    have H'' : X*x+K*X*y ≤ (1+K)*(X*S) := by
      dsimp [S]
      nlinarith only [mul_nonneg hK (mul_nonneg hX.le hx),mul_nonneg hX.le hy]
    exact (hR₁.trans (mul_le_mul_of_nonneg_left (H'.trans H'') (by linarith))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hAx : X*x = X^(a+2) := by
    dsimp [x]
    nth_rw 1 [← Real.rpow_one X]
    rw [← Real.rpow_add hX]; ring_nf
  have hAx₂ : X*x^2 = X^(2*a+3) := by
    dsimp [x]
    rw [pow_two]
    nth_rw 1 [← Real.rpow_one X]
    simp only [← Real.rpow_add hX]; ring_nf
  have hAx₃ : X*x^3 = X^(3*a+4) := by
    dsimp [x]
    rw [pow_succ,pow_two]
    nth_rw 1 [← Real.rpow_one X]
    simp only [← Real.rpow_add hX]; ring_nf
  have hR₂' : |V (V r) p| ≤ B*(X*J) := by
    have hW₂ : W^(2*m-2) ≤ K*X*z := by
      rw [show 2*m-2=m+(m-2) by ring,Real.rpow_add hW]
      exact mul_le_mul hCurve' hWz (by positivity) (by positivity)
    have H := add_le_add (add_le_add (le_of_eq hAx₂.symm)
      (mul_le_mul_of_nonneg_left hMQ (by positivity : 0 ≤ X^(a+2)))) hW₂
    have H' : X*x^2+X^(a+2)*Q+K*X*z ≤ (1+K)*(X*J) := by
      rw [← hAx]
      have hs : 0 ≤ K*(X*x^2+X*x*Q)+X*z := by dsimp [x,z,Q]; positivity
      dsimp [J]; nlinarith only [hs]
    exact (hR₂.trans (mul_le_mul_of_nonneg_left (H.trans H') (by linarith))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hR₃' : |V (V (V r)) p| ≤ B*(X*E) := by
    have he : X*(y*z) = W^(2*m-3) := by
      dsimp [y,z]
      calc
        _ = (W^(m-1)*W^(m-2))*(X^(1:ℝ)*(X^(-(1/2):ℝ)*X^(-(1/2):ℝ))) := by
          rw [Real.rpow_one]; ring
        _ = _ := by simp only [← Real.rpow_add hW,← Real.rpow_add hX]
                    rw [show 1+(-(1/2:ℝ)+ -(1/2))=0 by norm_num,Real.rpow_zero,mul_one]
                    ring_nf
    rw [← hAx₃,← hAx,← he] at hR₃
    apply hR₃.trans
    convert mul_le_mul_of_nonneg_right hCB (show 0 ≤ X*E by positivity) using 1
    dsimp [E,Q]; ring
  have hP₁' : |U (V φ) p| ≤ B*(i*S) := by
    apply hP₁.trans
    have he : i*S = X^a+W^(m-1)*X^(-(3/2):ℝ) := by
      dsimp [i,S,x,y]
      rw [mul_add,mul_left_comm (X^(-1:ℝ)) (W^(m-1))]
      simp only [← Real.rpow_add hX]
      ring_nf
    rw [← he]
    exact mul_le_mul_of_nonneg_right hCB (by positivity)
  have hP₂' : |U (V (V φ)) p| ≤ B*(i*(x^2+z)) := by
    apply hP₂.trans
    have he : i*(x^2+z) = X^(2*a+1)+W^(m-2)*X^(-(3/2):ℝ) := by
      dsimp [i,x,z]
      rw [mul_add,mul_left_comm (X^(-1:ℝ)) (W^(m-2)),pow_two,← mul_assoc]
      simp only [← Real.rpow_add hX]
      ring_nf
    rw [← he]
    exact mul_le_mul_of_nonneg_right hCB (by positivity)
  have hq (s : ℝ) (hs : s ≤ 0) (hs' : -(5/2:ℝ) ≤ s) :
      |(r p)^s| ≤ B*X^s := by
    have hnum : (4:ℝ)^(5/2:ℝ) = 32 := by
      rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    have h₄ := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show -s ≤ 5/2 by linarith)).trans hnum.le
    rw [abs_of_nonneg (Real.rpow_nonneg (hr p hp).le _)]
    calc
      _ ≤ (X/4)^s := Real.rpow_le_rpow_of_nonpos (by positivity) hrlo hs
      _ = 4^(-s)*X^s := by rw [Real.div_rpow hX.le (by norm_num),Real.rpow_neg (by norm_num)]
                           ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h₄.trans (le_max_left _ _)) (by positivity)
  have hvφ := contDiffOn_partialV (n := 2) hSol.2.2.2.2.1 hSol.2.1
  have hc₁ := partialU_partialV_comm (hSol.2.2.2.2.1.of_le (by norm_num))
    hSol.2.1 hp (hcl hp)
  have hc₂ := partialU_partialV_comm hvφ hSol.2.1 hp (hcl hp)
  have hc₃ : partialV D (partialV D (partialU D φ)) p =
      partialU D (partialV D (partialV D φ)) p := by
    rw [partialV_congr (g := U (V φ)) (fun q hq =>
      (partialU_partialV_comm (hSol.2.2.2.2.1.of_le (by norm_num))
        hSol.2.1 hq (hcl hq)).symm) hp]
    exact hc₂.symm
  have hSource := riiD3Phi_integrand hSol hr hp
  change V (V (fun q => (1/2:ℝ)*(r q)^(-1/2:ℝ)*V r q*U φ q)) p = _ at hSource
  rw [hSource,← hc₁,hc₃]
  have h₁ := scalarThird_polynomial_bound hB
    (Real.rpow_nonneg hX.le (-5/2:ℝ)) (Real.rpow_nonneg hX.le (-3/2:ℝ)) hj
    (mul_nonneg hX.le hS) (mul_nonneg hX.le hJ) (mul_nonneg hX.le hE)
    hi (mul_nonneg hi hS) (mul_nonneg hi (by positivity))
    (hq (-5/2) (by norm_num) (by norm_num)) (hq (-3/2) (by norm_num) (by norm_num))
    (hq (-1/2) (by norm_num) (by norm_num)) hR₁' hR₂' hR₃'
    (hP₀.trans (mul_le_mul_of_nonneg_right hCB hi)) hP₁' hP₂'
  apply h₁.trans
  have hiX : X*i = 1 := by dsimp [i]; rw [Real.rpow_neg_one,mul_inv_cancel₀ hX.ne']
  have hi₃ : X^(-3/2:ℝ) = j*i := by dsimp [i,j]; rw [← Real.rpow_add hX]; norm_num
  have hi₅ : X^(-5/2:ℝ) = j*i^2 := by
    dsimp [i,j]
    rw [pow_two,← Real.rpow_add hX,← Real.rpow_add hX]
    norm_num
  have hLast : S*(x^2+z) ≤ (3+k)*E := by
    apply le_trans _ hBound.2
    apply mul_le_mul_of_nonneg_left _ hS
    change x^2+z ≤ x^2+x*Q+z
    have hXQ : 0 ≤ x*Q := by dsimp [x,Q]; positivity
    linarith only [hXQ]
  have hSum : S^3+3*S*J+S^2*S+E+2*J*S+S*(x^2+z) ≤
      (8*k+6*(3+k)+1)*E := by
    have H₁ := hBound.1
    have H₂ := hBound.2
    change S^3 ≤ 4*k*E at H₁
    change S*J ≤ (3+k)*E at H₂
    nlinarith only [H₁,H₂,hLast]
  have hg : j*E = X^(3*a+5/2)+W^(m-2)*T^(-(1/2):ℝ)*X^(a+1/2)+
      W^(2*m-3)*X^(-(3/2):ℝ) := by
    dsimp [j,E,x,Q,y,z]
    rw [show (-1:ℝ)/2=-(1/2) by ring]
    calc
      _ = (X^(-(1/2):ℝ)*((X^(a+1)*X^(a+1))*X^(a+1)))+
          (W^(m-2)*T^(-(1/2):ℝ))*(X^(-(1/2):ℝ)*X^(a+1))+
          (W^(m-1)*W^(m-2))*(X^(-(1/2):ℝ)*(X^(-(1/2):ℝ)*X^(-(1/2):ℝ))) := by ring
      _ = _ := by simp only [← Real.rpow_add hW,← Real.rpow_add hX]; ring_nf
  rw [← hg,hi₅,hi₃]
  calc
    _ = B^5*j*((X*i)^3*S^3+3*(X*i)^2*S*J+(X*i)^2*S^2*S+
        (X*i)*E+2*(X*i)*J*S+(X*i)*S*(x^2+z)) := by ring
    _ = B^5*j*(S^3+3*S*J+S^2*S+E+2*J*S+S*(x^2+z)) := by rw [hiX]; ring
    _ ≤ B^5*j*((8*k+6*(3+k)+1)*E) :=
      mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by ring

end CriticalCollapse.EpsChainB
