module

public import CriticalCollapse.Proofs.BpChainB.DuPhiWeights

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-a#du-phi,:
a1, F8a, S9 and P2 bound the complete Z1 slice majorant. -/
theorem scalar_D_coefficient {p : ℕ} (hp : 2 ≤ p)
    {L U A z gamma b s x lam v D : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hz : 0 < z) (hzU : z ≤ U)
    (hg : 0 ≤ gamma) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hP2 : |lam| *v^(p+1/4 : ℝ) ≤
      Real.exp (-b)*z^(1/2+1/(10*p) : ℝ)*Real.sqrt gamma)
    (hF1 : Real.exp (-b)*gamma ≤ 2*A)
    (hF8a : Real.sqrt (z*gamma)*Real.exp (-b)*x ≤ (32*A/L)*s)
    (hS9 : 26000000*L*A*(v*s) ≤ 1)
    (hvs : 0 ≤ v*s)
    (hd : D ≤ M1 L*|lam| *v^(p+1)*Real.exp (-b)*x+200*lam^2*v^(2*p+1)) :
    400*Real.sqrt L*v*Real.sqrt (z*gamma)/z*D ≤
      (1+160000*Real.sqrt L*A*U*(max 1 U)^(1/20 : ℝ))*(|lam| *v^(p+1)/z) := by
  let B := |lam| *v^(p+1)/z
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq := scalar_quadratic_weight hp hz hzU hg hA hv hv1 hP2 hF1
  have h1 := mul_le_mul_of_nonneg_left hF8a
    (show 0 ≤ 400*Real.sqrt L*M1 L*v*B by unfold M1; positivity)
  have hc : (400*Real.sqrt L*M1 L*v*B)*((32*A/L)*s) =
      (25600000*L*A*(v*s))*B := by
    rw [M1,radius_L_three_halves hL.le]
    calc
      _ = 25600000*(Real.sqrt L)^2*A*(v*s)*B := by field_simp; ring
      _ = _ := by rw [Real.sq_sqrt hL.le]
  rw [hc] at h1
  have hcoef : 25600000*L*A*(v*s) ≤ 1 := by
    have hh : 0 ≤ L*A*(v*s) := by positivity
    nlinarith only [hS9,hh]
  have h2 := mul_le_mul_of_nonneg_right hcoef hB
  have h3 := mul_le_mul_of_nonneg_left hq (show 0 ≤ 80000*Real.sqrt L by positivity)
  have h4 := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 400*Real.sqrt L*v*Real.sqrt (z*gamma)/z by positivity)
  have hexp : v*v^(2*p+1) = v^(2*p+2) := by rw [← pow_succ']
  have heq : 400*Real.sqrt L*v*Real.sqrt (z*gamma)/z*
      (M1 L*|lam| *v^(p+1)*Real.exp (-b)*x+200*lam^2*v^(2*p+1)) =
      (400*Real.sqrt L*M1 L*v*B)*(Real.sqrt (z*gamma)*Real.exp (-b)*x)+
      80000*Real.sqrt L*(lam^2*v^(2*p+2)*Real.sqrt (z*gamma)/z) := by
    rw [← hexp]
    dsimp [B]
    ring
  rw [heq] at h4
  change _ ≤ (1+160000*Real.sqrt L*A*U*(max 1 U)^(1/20 : ℝ))*B
  nlinarith only [h1,h2,h3,h4]

/-- BP-PERT-a#du-phi,:
the complete cubic cone weight equals (exp(-b)*gamma)^(3/2). -/
theorem scalar_cubic_cone_weight {z gamma b : ℝ} (hz : 0 < z) (hg : 0 ≤ gamma) :
    Real.exp (-b)*Real.sqrt (z*gamma)/z*
      Real.exp (-b/2)*z^(1/2 : ℝ)*gamma = (Real.exp (-b)*gamma)^(3/2 : ℝ) := by
  rw [radius_L_three_halves (mul_nonneg (Real.exp_pos _).le hg),
    Real.sqrt_mul hz.le,← Real.sqrt_eq_rpow,Real.exp_half,
    Real.sqrt_mul (Real.exp_pos _).le]
  have hs := Real.sq_sqrt hz.le
  field_simp
  calc
    _ = Real.sqrt z^2*(Real.sqrt gamma*gamma) := by ring
    _ = _ := by rw [hs]; ring

/-- BP-PERT-a#du-phi,:
a4, P2 and F1 bound the complete Z3 slice majorant. -/
theorem scalar_Q_coefficient {p : ℕ} (hp : 2 ≤ p)
    {L U A z gamma b lam v Q : ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hz : 0 < z) (hzU : z ≤ U)
    (hg : 0 ≤ gamma) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hP2 : |lam| *v^(p+1/4 : ℝ) ≤
      Real.exp (-b)*z^(1/2+1/(10*p) : ℝ)*Real.sqrt gamma)
    (hF1 : Real.exp (-b)*gamma ≤ 2*A)
    (hQ : Q ≤ K41 L U A*|lam| *v^(p+1)*Real.exp (-b/2)*z^(1/2 : ℝ)*gamma+
      K42 L U*lam^2*v^(2*p+1)*gamma) :
    200*Real.sqrt L*v*Real.exp (-b)*Real.sqrt (z*gamma)/z*Q ≤
      (200*Real.sqrt L*(2*A)^(3/2 : ℝ)*U*K41 L U A+
        800*Real.sqrt L*A^2*U*(max 1 U)^(1/20 : ℝ)*K42 L U)*
        (|lam| *v^(p+1)/z) := by
  let B := |lam| *v^(p+1)/z
  have hU : 0 < U := hz.trans_le hzU
  have hK41 : 0 ≤ K41 L U A := by unfold K41; positivity
  have hK42 : 0 ≤ K42 L U := by unfold K42; positivity
  have hq := scalar_quadratic_weight hp hz hzU hg hA hv hv1 hP2 hF1
  have hq' := mul_le_mul hq hF1
    (mul_nonneg (Real.exp_pos _).le hg)
    (by positivity : 0 ≤ 2*A*U*(max 1 U)^(1/20 : ℝ)*B)
  have hlin := Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le hg) hF1 (by norm_num : (0 : ℝ) ≤ 3/2)
  have hvz : v*z ≤ U := by nlinarith only [mul_le_mul_of_nonneg_right hv1 hz.le,hzU]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlin' := mul_le_mul hlin hvz (mul_nonneg hv hz.le) (Real.rpow_nonneg (by positivity : 0 ≤ 2*A) _)
  have h1 := mul_le_mul_of_nonneg_left hlin' (show 0 ≤ 200*Real.sqrt L*K41 L U A*B by positivity)
  have h2 := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 200*Real.sqrt L*K42 L U by positivity)
  have h3 := mul_le_mul_of_nonneg_left hQ
    (show 0 ≤ 200*Real.sqrt L*v*Real.exp (-b)*Real.sqrt (z*gamma)/z by positivity)
  have heq : 200*Real.sqrt L*v*Real.exp (-b)*Real.sqrt (z*gamma)/z*
      (K41 L U A*|lam| *v^(p+1)*Real.exp (-b/2)*z^(1/2 : ℝ)*gamma+
        K42 L U*lam^2*v^(2*p+1)*gamma) =
      200*Real.sqrt L*K41 L U A*B*((Real.exp (-b)*gamma)^(3/2 : ℝ)*(v*z))+
      200*Real.sqrt L*K42 L U*((lam^2*v^(2*p+2)*Real.sqrt (z*gamma)/z)*(Real.exp (-b)*gamma)) := by
    rw [← scalar_cubic_cone_weight hz hg]
    dsimp [B]
    rw [show 2*p+2 = (2*p+1)+1 by omega,pow_succ]
    field_simp
    <;> ring
  rw [heq] at h3
  change _ ≤ (200*Real.sqrt L*(2*A)^(3/2 : ℝ)*U*K41 L U A+
    800*Real.sqrt L*A^2*U*(max 1 U)^(1/20 : ℝ)*K42 L U)*B
  nlinarith only [h1,h2,h3]

end CriticalCollapse.BpChainB
