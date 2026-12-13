module

public import CriticalCollapse.Proofs.RrChainD.Transport

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): exact expansion
of the complete second-lapse source majorant into its seven integrable
monomials, including the zero outgoing edge. -/
theorem strip2G_secondLapsePolynomial {U W a m q : ℝ}
    (hU : 0 < U) (hW : 0 ≤ W) (hm : 4 ≤ m) :
    U^(-1 : ℝ)*(U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2))^2+
      (U^(a+2)+W^(2*m-1))*U^(-2 : ℝ)*(U^(a+1)+W^(m-1)*U^(-(1 : ℝ)/2))+
      U^(-1 : ℝ)*(U^(2*a+2)+W^(m-2)*U^(-(1 : ℝ)/2))+
      U^a*(U^(a+1)+W^(m-1-q)) =
    4*U^(2*a+1)+3*W^(m-1)*U^(a-(1 : ℝ)/2)+W^(2*m-2)*U^(-2 : ℝ)+
      W^(2*m-1)*U^(a-1)+W^(3*m-2)*U^(-(5 : ℝ)/2)+
      W^(m-2)*U^(-(3 : ℝ)/2)+W^(m-1-q)*U^a := by
  have t1 : U^(-1 : ℝ)*(U^(a+1))^2 = U^(2*a+1) := by
    rw [← Real.rpow_mul_natCast hU.le, ← Real.rpow_add hU]
    congr 1
    ring
  have t2 : U^(-1 : ℝ)*U^(a+1)*U^(-(1 : ℝ)/2) = U^(a-(1 : ℝ)/2) := by
    rw [← Real.rpow_add hU, ← Real.rpow_add hU]
    congr 1
    ring
  have t3 : U^(-1 : ℝ)*(U^(-(1 : ℝ)/2))^2 = U^(-2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hU.le, ← Real.rpow_add hU]
    norm_num
  have t4 : U^(a+2)*U^(-2 : ℝ)*U^(a+1) = U^(2*a+1) := by
    rw [← Real.rpow_add hU, ← Real.rpow_add hU]
    congr 1
    ring
  have t5 : U^(a+2)*U^(-2 : ℝ)*U^(-(1 : ℝ)/2) = U^(a-(1 : ℝ)/2) := by
    rw [← Real.rpow_add hU, ← Real.rpow_add hU]
    congr 1
    ring
  have t6 : U^(-2 : ℝ)*U^(a+1) = U^(a-1) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have t7 : U^(-2 : ℝ)*U^(-(1 : ℝ)/2) = U^(-(5 : ℝ)/2) := by
    rw [← Real.rpow_add hU]
    norm_num
  have t8 : U^(-1 : ℝ)*U^(2*a+2) = U^(2*a+1) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have t9 : U^(-1 : ℝ)*U^(-(1 : ℝ)/2) = U^(-(3 : ℝ)/2) := by
    rw [← Real.rpow_add hU]
    norm_num
  have t10 : U^a*U^(a+1) = U^(2*a+1) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have w1 : (W^(m-1))^2 = W^(2*m-2) := by
    rw [← Real.rpow_mul_natCast hW]
    congr 1
    ring
  have w2 : W^(2*m-1)*W^(m-1) = W^(3*m-2) := by
    rw [← Real.rpow_add_of_nonneg hW (by linarith) (by linarith)]
    congr 1
    ring
  calc
    _ = U^(-1 : ℝ)*(U^(a+1))^2+2*W^(m-1)*(U^(-1 : ℝ)*U^(a+1)*U^(-(1 : ℝ)/2))+
        (W^(m-1))^2*(U^(-1 : ℝ)*(U^(-(1 : ℝ)/2))^2)+
        U^(a+2)*U^(-2 : ℝ)*U^(a+1)+W^(m-1)*(U^(a+2)*U^(-2 : ℝ)*U^(-(1 : ℝ)/2))+
        W^(2*m-1)*(U^(-2 : ℝ)*U^(a+1))+(W^(2*m-1)*W^(m-1))*(U^(-2 : ℝ)*U^(-(1 : ℝ)/2))+
        U^(-1 : ℝ)*U^(2*a+2)+W^(m-2)*(U^(-1 : ℝ)*U^(-(1 : ℝ)/2))+
        U^a*U^(a+1)+W^(m-1-q)*U^a := by ring
    _ = _ := by rw [t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,w1,w2]; ring

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the mixed scalar
source bound follows from the actual frozen scalar wave equation and the
radius/first scalar rows, with explicit coefficient C^3. -/
theorem strip2G_scalarMixedBound {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) {U R P C : ℝ}
    (hU : 0 < U) (hR : 0 ≤ R) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hr : 0 < r p) (hRadius : U ≤ C*r p)
    (hRu : |partialU D r p| ≤ C) (hRv : |partialV D r p| ≤ C*R)
    (hFu : |partialU D φ p| ≤ C*U^(-1 : ℝ)) (hFv : |partialV D φ p| ≤ C*P) :
    |partialU D (partialV D φ) p| ≤ C^3*(U^(-1 : ℝ)*P+R*U^(-2 : ℝ)) := by
  let Q := U^(-1 : ℝ)*P+R*U^(-2 : ℝ)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have t1 : U*U^(-1 : ℝ) = 1 := by rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hU.ne'
  have t2 : U*U^(-2 : ℝ) = U^(-1 : ℝ) := by
    calc
      _ = U^(1 : ℝ)*U^(-2 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hU]; norm_num
  have he : U*Q = P+R*U^(-1 : ℝ) := by
    dsimp only [Q]
    calc
      _ = (U*U^(-1 : ℝ))*P+R*(U*U^(-2 : ℝ)) := by ring
      _ = _ := by rw [t1,t2,one_mul]
  have Hw := (hsol.2.2.2.2.2.2 p hp).1
  have HT := abs_sub (-(partialU D r p*partialV D φ p)) (partialV D r p*partialU D φ p)
  rw [← Hw,abs_mul,abs_mul,abs_of_pos hr,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_neg,
    abs_mul,abs_mul] at HT
  have H1 := mul_le_mul hRu hFv (abs_nonneg _) hC
  have H2 := mul_le_mul hRv hFu (abs_nonneg _) (by positivity)
  have HS : 2*r p*|partialU D (partialV D φ) p| ≤ C^2*(P+R*U^(-1 : ℝ)) := by
    nlinarith only [HT,H1,H2]
  rw [← he] at HS
  have HR := mul_le_mul_of_nonneg_left hRadius (mul_nonneg (sq_nonneg C) hQ)
  have H0 : 0 ≤ C^3*r p*Q := by positivity
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*r p)).mp
  change _ ≤ 2*r p*(C^3*Q)
  nlinarith only [HS,HR,H0]

end CriticalCollapse.RrChainD
