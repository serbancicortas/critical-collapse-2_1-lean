module

public import CriticalCollapse.Proofs.BpChainB.ThetaEnergy
public import CriticalCollapse.Proofs.BpChainB.AbsorptionAlgebra
public import CriticalCollapse.Proofs.BpChainB.RadiusConeProducts

@[expose] public section
namespace CriticalCollapse.BpChainB

/-- BP-PERT-a#absorption (3.6),:
one substitution of the actual excess majorant into the energy inequality,
with F8a/F8d and S8/S9, yields the source B1/B2 coefficients. No smallness
of the logarithmic lapse difference is assumed. This is an algebraic helper. -/
theorem absorption_theta_pass {p : ℕ} {L U A z gamma b s x lam v T Theta d : ℝ}
    (hL : 0 < L) (hU : 0 ≤ U) (hA : 0 ≤ A) (hz : 0 ≤ z)
    (hg : 0 ≤ gamma) (hv : 0 ≤ v)
    (hS8 : 330000*L*A*U*v ≤ 1) (hS9 : 26000000*L*A*(v*s) ≤ 1)
    (hF8a : z*gamma*Real.exp (-b)*x ≤ (32*A/L)*s*Real.sqrt (z*gamma))
    (hF8d : z*gamma ≤ 2*A*U*Real.exp b)
    (hd : d ≤ M1 L*|lam| *v^(p+1)*Real.exp (-b)*x+200*lam^2*v^(2*p+1)+Real.exp (-b)*T)
    (hTheta : Theta ≤ 40000*L*v*z*gamma*d+
      2000*Real.sqrt L*|lam| *v^(p+1)*Real.sqrt (z*gamma)+50*lam^2*v^(2*p+1)*Real.exp b) :
    Theta ≤ 40000*L*T*v*z*gamma*Real.exp (-b)+
      2100*Real.sqrt L*|lam| *v^(p+1)*Real.sqrt (z*gamma)+100*lam^2*v^(2*p+1)*Real.exp b := by
  have hF8a' : L*z*gamma*Real.exp (-b)*x ≤ 32*A*s*Real.sqrt (z*gamma) := by
    have hh := mul_le_mul_of_nonneg_left hF8a hL.le
    calc
      _ ≤ L*((32*A/L)*s*Real.sqrt (z*gamma)) := by nlinarith only [hh]
      _ = _ := by field_simp
  have h1 := mul_le_mul_of_nonneg_left hF8a'
    (show 0 ≤ 40000*v*M1 L*|lam| *v^(p+1) by unfold M1; positivity)
  have h2 := mul_le_mul_of_nonneg_left hF8d
    (show 0 ≤ 8000000*L*v*lam^2*v^(2*p+1) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 40000*L*v*z*gamma by positivity)
  have h4 := mul_le_mul_of_nonneg_right (bpPertA_absorption_beta1 hS9)
    (show 0 ≤ |lam| *v^(p+1)*Real.sqrt (z*gamma) by positivity)
  have h5 := mul_le_mul_of_nonneg_right (bpPertA_absorption_beta2 hS8)
    (show 0 ≤ lam^2*v^(2*p+1)*Real.exp b by positivity)
  rw [M1,radius_L_three_halves hL.le] at h1 h3
  nlinarith only [hTheta,h1,h2,h3,h4,h5]


/-- BP-PERT-a#absorption (3.6),:
one substitution of the actual excess majorant into the energy inequality,
with F8a/F8d and S9, retains the exact quadratic coefficient needed in (3.7). No smallness
of the logarithmic lapse difference is assumed. This is an algebraic helper. -/
theorem absorption_theta_pass_precise {p : ℕ} {L U A z gamma b s x lam v T Theta d : ℝ}
    (hL : 0 < L) (hU : 0 ≤ U) (hA : 0 ≤ A) (hz : 0 ≤ z)
    (hg : 0 ≤ gamma) (hv : 0 ≤ v)
    (hS9 : 26000000*L*A*(v*s) ≤ 1)
    (hF8a : z*gamma*Real.exp (-b)*x ≤ (32*A/L)*s*Real.sqrt (z*gamma))
    (hF8d : z*gamma ≤ 2*A*U*Real.exp b)
    (hd : d ≤ M1 L*|lam| *v^(p+1)*Real.exp (-b)*x+200*lam^2*v^(2*p+1)+Real.exp (-b)*T)
    (hTheta : Theta ≤ 40000*L*v*z*gamma*d+
      2000*Real.sqrt L*|lam| *v^(p+1)*Real.sqrt (z*gamma)+50*lam^2*v^(2*p+1)*Real.exp b) :
    Theta ≤ 40000*L*T*v*z*gamma*Real.exp (-b)+
      2100*Real.sqrt L*|lam| *v^(p+1)*Real.sqrt (z*gamma)+
      (50+16000000*L*A*U*v)*lam^2*v^(2*p+1)*Real.exp b := by
  have hF8a' : L*z*gamma*Real.exp (-b)*x ≤ 32*A*s*Real.sqrt (z*gamma) := by
    have hh := mul_le_mul_of_nonneg_left hF8a hL.le
    calc
      _ ≤ L*((32*A/L)*s*Real.sqrt (z*gamma)) := by nlinarith only [hh]
      _ = _ := by field_simp
  have h1 := mul_le_mul_of_nonneg_left hF8a'
    (show 0 ≤ 40000*v*M1 L*|lam| *v^(p+1) by unfold M1; positivity)
  have h2 := mul_le_mul_of_nonneg_left hF8d
    (show 0 ≤ 8000000*L*v*lam^2*v^(2*p+1) by positivity)
  have h3 := mul_le_mul_of_nonneg_left hd (show 0 ≤ 40000*L*v*z*gamma by positivity)
  have h4 := mul_le_mul_of_nonneg_right (bpPertA_absorption_beta1 hS9)
    (show 0 ≤ |lam| *v^(p+1)*Real.sqrt (z*gamma) by positivity)
  rw [M1,radius_L_three_halves hL.le] at h1 h3
  nlinarith only [hTheta,h1,h2,h3,h4]

end CriticalCollapse.BpChainB
