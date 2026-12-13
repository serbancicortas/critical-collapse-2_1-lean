module

public import CriticalCollapse.Proofs.RrChainD.ScalarSecondSourceBound
public import CriticalCollapse.Proofs.RrChainD.ScalarSecondWeights

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): the radius
correction in the differentiated scalar, at either cone scale, fits the
full square-root G3 weight with one uniform coefficient. -/
theorem strip2G_scalarSecondCorrection {T W a m K : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hK : 1 ≤ K) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*T^((1 : ℝ)/2)) :
    (T^(a+2)+W^(2*m-1))*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2))*T^(-(1 : ℝ)/2) ≤
      4*K^2*(T^(2*a+(5 : ℝ)/2)+W^(m-2)) := by
  let q := m/(a+2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq2 : q ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hK0 : 0 ≤ K := by linarith
  have t1 : T^(a+2)*T^(a+1)*T^(-(1 : ℝ)/2) = T^(2*a+(5 : ℝ)/2) := by
    rw [← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; ring
  have t2 : T^(a+2)*(T^(-(1 : ℝ)/2))^2 = T^(a+1) := by
    rw [← Real.rpow_mul_natCast hT.le, ← Real.rpow_add hT]; congr 1; ring
  have t3 : T^(a+1)*T^(-(1 : ℝ)/2) = T^(a+(1 : ℝ)/2) := by
    rw [← Real.rpow_add hT]; congr 1; ring
  have t4 : (T^(-(1 : ℝ)/2))^2 = T^(-1 : ℝ) := by
    rw [← Real.rpow_mul_natCast hT.le]; norm_num
  have w1 : W^(2*m-1)*W^(m-1) = W^(3*m-2) := by
    rw [← Real.rpow_add_of_nonneg hW (by linarith) (by linarith)]; congr 1; ring
  have HE : (T^(a+2)+W^(2*m-1))*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2))*T^(-(1 : ℝ)/2) =
      T^(2*a+(5 : ℝ)/2)+W^(m-1)*T^(a+1)+W^(2*m-1)*T^(a+(1 : ℝ)/2)+W^(3*m-2)*T^(-1 : ℝ) := by
    calc
      _ = T^(a+2)*T^(a+1)*T^(-(1 : ℝ)/2)+W^(m-1)*(T^(a+2)*(T^(-(1 : ℝ)/2))^2)+
          W^(2*m-1)*(T^(a+1)*T^(-(1 : ℝ)/2))+(W^(2*m-1)*W^(m-1))*(T^(-(1 : ℝ)/2))^2 := by ring
      _ = _ := by rw [t1,t2,t3,t4,w1]
  have H1 : W^(m-1)*T^(a+1) ≤ W^(m-2) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hW _) (Real.rpow_le_one hT.le hT1 (by linarith))).trans
      (Real.rpow_le_rpow_of_exponent_ge' hW hW1 (by linarith) (by linarith))
  have H2 : W^(2*m-1)*T^(a+(1 : ℝ)/2) ≤ W^(m-2) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hW _) (Real.rpow_le_one hT.le hT1 (by linarith))).trans
      (Real.rpow_le_rpow_of_exponent_ge' hW hW1 (by linarith) (by linarith))
  have HW := strip2_widthPowerLoss hT hW hK0 hq (by norm_num : (0 : ℝ) ≤ 1)
    (b := 3*m-2) (by linarith) hwidth
  norm_num only [mul_one,Real.rpow_two] at HW
  have H3 := HW.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' hW hW1 (by linarith : 0 ≤ m-2)
      (by linarith : m-2 ≤ 3*m-2-2*q)) (sq_nonneg K))
  have H4 : 1 ≤ K^2 := one_le_pow₀ hK
  have N1 : 0 ≤ T^(2*a+(5 : ℝ)/2) := by positivity
  have N2 : 0 ≤ W^(m-2) := by positivity
  have C1 := mul_le_mul_of_nonneg_right H4 N1
  have C2 := mul_le_mul_of_nonneg_right H4 N2
  rw [HE]
  nlinarith only [H1,H2,H3,N1,N2,C1,C2]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): multiplication
by the square root of ingoing time gives exactly the norm used in the
G3 transport. No estimate or endpoint approximation is involved. -/
theorem strip2G_scalarSecondWeightIdentity {T W a m : ℝ} (hT : 0 < T) :
    Real.sqrt T*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)) =
      T^(2*a+(5 : ℝ)/2)+W^(m-2) := by
  rw [Real.sqrt_eq_rpow,mul_add,← mul_assoc,
    ← Real.rpow_add hT,show (1 : ℝ)/2+(2*a+2) = 2*a+(5 : ℝ)/2 by ring]
  have H : T^((1 : ℝ)/2)*T^(-(1 : ℝ)/2) = 1 := by rw [← Real.rpow_add hT]; norm_num
  nlinarith only [congrArg (fun x => W^(m-2)*x) H]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): the allowed
outgoing first and second scalar data yield the complete differentiated
square-root datum, including its radius correction. -/
theorem strip2G_scalarSecondDatum {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ q ∈ D, 0 < r q) {p : ℝ × ℝ} (hp : p ∈ D) {T W a m K C : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (hK : 1 ≤ K) (hC : 1 ≤ C) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : W^(m/(a+2)) ≤ K*T^((1 : ℝ)/2))
    (hRadius : T ≤ C*r p) (hr : r p ≤ C*T)
    (hRv : |partialV D r p| ≤ C*(T^(a+2)+W^(2*m-1)))
    (hFv : |partialV D φ p| ≤ C*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)))
    (hFvv : |partialV D (partialV D φ) p| ≤ C*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2))) :
    |partialV D (fun q => Real.sqrt (r q)*partialV D φ q) p| ≤
      (C^2+4*C^3*K^2)*(T^(2*a+(5 : ℝ)/2)+W^(m-2)) := by
  let S := Real.sqrt (r p)
  let N := T^(2*a+(5 : ℝ)/2)+W^(m-2)
  have hC0 : 0 ≤ C := by linarith
  have hS : 0 < S := Real.sqrt_pos.mpr (hrpos p hp)
  have hSUp : S ≤ C*Real.sqrt T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hT.le]
    exact hr.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hC] : C ≤ C^2) hT.le)
  have hSInv := strip2G_inverseSqrtRadius hT (hrpos p hp) hC hRadius
  have H1 : |Real.sqrt (r p)*partialV D (partialV D φ) p| ≤ C^2*N := by
    rw [abs_mul,abs_of_pos hS]
    have H := mul_le_mul hSUp hFvv (abs_nonneg _) (by positivity)
    calc
      _ ≤ (C*Real.sqrt T)*(C*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2))) := H
      _ = C^2*(Real.sqrt T*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2))) := by ring
      _ = _ := by rw [strip2G_scalarSecondWeightIdentity hT]
  have H2 : |partialV D r p*partialV D φ p/(2*Real.sqrt (r p))| ≤ 4*C^3*K^2*N := by
    have H := mul_le_mul (mul_le_mul hRv hFv (abs_nonneg _) (by positivity)) hSInv
      (by positivity) (by positivity)
    have HC := mul_le_mul_of_nonneg_left (strip2G_scalarSecondCorrection hT hT1 hW hW1 hK ha hm hwidth)
      (pow_nonneg hC0 3)
    have HD : |partialV D r p*partialV D φ p/(2*S)| ≤ |partialV D r p| *|partialV D φ p| *S⁻¹ := by
      simp only [abs_div,abs_mul,abs_of_pos hS,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [div_mul_eq_div_div,div_eq_mul_inv]
      nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg (partialV D r p)) (abs_nonneg (partialV D φ p))) (inv_nonneg.mpr hS.le)]
    dsimp only [N]
    dsimp only [S] at HD
    nlinarith only [H,HC,HD]
  rw [strip2G_scalarSecondJet hsol hrpos hp]
  exact (abs_add_le _ _).trans (by dsimp only [N] at *; nlinarith only [H1,H2])

end CriticalCollapse.RrChainD
