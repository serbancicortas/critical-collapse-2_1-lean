module

public import CriticalCollapse.Proofs.BpChainB.TermIIConeIntegrals
public import CriticalCollapse.Proofs.BpChainB.RadiusConeProducts

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-b#terms, and L.426:
squaring the source F7 comparison gives exactly its normalized cone weight. -/
theorem source_F7_square {L A r b x s S : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hr : 0 < r) (hx : 0 ≤ x)
    (hs : 0 ≤ s) (hsS : s ≤ S)
    (hF7 : Real.exp (-b/2)*x ≤ Real.sqrt (2*A)*r^(-1/2 : ℝ)*(16/L)*s) :
    Real.exp (-b)*x^2 ≤ (512*A/L^2)*r⁻¹*S^2 := by
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.exp (-b/2)*x) hF7 2
  have he : Real.exp (-b/2)^2 = Real.exp (-b) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hp : (r^(-1/2 : ℝ))^2 = r⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le]
    norm_num [Real.rpow_neg_one]
  simp only [mul_pow,he,hp,Real.sq_sqrt (show 0 ≤ 2*A by positivity),div_pow] at hsq
  have hss := pow_le_pow_left₀ hs hsS 2
  calc
    _ ≤ (2*A)*r⁻¹*(16/L)^2*s^2 := by simpa only [div_pow] using hsq
    _ ≤ (2*A)*r⁻¹*(16/L)^2*S^2 := by gcongr
    _ = _ := by ring

/-- BP-PERT-b#terms, and L.428:
the exact square of the first source refined coefficient. -/
theorem source_M1_square {L : ℝ} (hL : 0 ≤ L) :
    M1 L^2 = 4000000*L^3 := by
  unfold M1
  rw [radius_L_three_halves hL]
  rw [mul_pow,mul_pow,Real.sq_sqrt hL]
  ring

/-- BP-PERT-b#terms,: the exact
height factorizations for both quadratic cone densities, including z=0. -/
theorem source_quadratic_height_factors {p : ℕ} {z lam : ℝ} (hz : 0 ≤ z) :
    (lam^2*z^(2*p+1/2 : ℝ))*(lam^2*z^(2*p+7/2 : ℝ)) = lam^4*z^(4*p+4) ∧
    (lam^2*z^(2*p+1/2 : ℝ))*(lam^2*z^(2*p+3/2 : ℝ)) = lam^4*z^(4*p+2) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpow (a b : ℝ) (hab : 0 < a+b) : z^a*z^b = z^(a+b) :=
    (Real.rpow_add' hz hab.ne').symm
  have he (a b : ℝ) (hab : 0 < a+b) :
      (lam^2*z^a)*(lam^2*z^b) = lam^4*z^(a+b) := by
    calc
      _ = lam^4*(z^a*z^b) := by ring
      _ = _ := by rw [hpow a b hab]
  constructor
  · rw [he _ _ (by positivity), ← Real.rpow_natCast z (4*p+4)]
    congr 1
    congr 1
    push_cast
    ring
  · rw [he _ _ (by positivity), ← Real.rpow_natCast z (4*p+2)]
    congr 1
    congr 1
    push_cast
    ring

/-- BP-PERT-b#terms,: squares of the
two linear source height factors with all numerical coefficients retained. -/
theorem source_linear_height_factors {p : ℕ} {L z lam : ℝ} (hL : 0 ≤ L) :
    (M1 L*|lam| *z^(p+2))^2 = 4000000*L^3*lam^2*z^(2*p+4) ∧
    (2100*Real.sqrt L*|lam| *z^(p+1))^2 = 4410000*L*lam^2*z^(2*p+2) := by
  have hpow (n : ℕ) : (z^n)^2 = z^(2*n) := by rw [← pow_mul]; congr 1; omega
  constructor
  · rw [mul_pow,mul_pow,source_M1_square hL,sq_abs,hpow]
    congr 1
  · rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL,sq_abs,hpow]
    rw [show 2*(p+1) = 2*p+2 by omega]
    ring

end CriticalCollapse.BpChainB
