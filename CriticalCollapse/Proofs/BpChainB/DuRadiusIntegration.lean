module

public import CriticalCollapse.Proofs.BpChainB.PowerIntegrals
public import CriticalCollapse.Proofs.BpChainB.RadiusConeProducts

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-a#du-r,: integration of all
six radius contributions, after F3/F8b/F8c convert their cone weights.
The numerical K41/K42 are the source constants and do not depend on p or lambda.
This is an analytic helper; the field estimates are derived separately. -/
theorem duRadius_integrated_majorant {p : ℕ} (hp : 2 ≤ p)
    {L U A v s lam H gamma : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hA : 0 ≤ A)
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hs : 0 ≤ s) (hvs : v*s ≤ 1)
    (hH : 0 ≤ H) (hg : 0 ≤ gamma)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 v))
    (hbound : ∀ t ∈ Icc 0 v, |F t| ≤
      (16*Real.sqrt (2*A)*M1 L/(L*U)*s*|lam| *H)*t^(p+2) +
      (200*lam^2*gamma)*t^(2*p+2) +
      (2100*Real.sqrt L*U*Real.sqrt (2*A)*|lam| *H)*t^(p+1) +
      (100*U*lam^2*gamma)*t^(2*p+1) +
      (16*Real.exp (1/2)*Real.sqrt (2*A)*M1 L/L*s*|lam| *H)*t^(p+1) +
      (200*Real.exp (1/2)*U*lam^2*gamma)*t^(2*p+1)) :
    (L/2)*|∫ t in (0 : ℝ)..v, F t| ≤
      K41 L U A * |lam| * v^(p+1)*H + K42 L U * lam^2*v^(2*p+1)*gamma := by
  have hi := integral_six_terms hp hv (by unfold M1; positivity) (by positivity)
    (by positivity) (by positivity) (by unfold M1; positivity) (by positivity) hF hbound
  have hi' := mul_le_mul_of_nonneg_left hi (show 0 ≤ L/2 by positivity)
  let c1 := Real.sqrt (2*A)*L^(3/2 : ℝ)*
    (3200/U*v*(v*s)+(525/2 : ℝ)*U*v+4000*Real.exp (1/2)*(v*s))
  let c2 := L*((100/7 : ℝ)*v^2+((25/3 : ℝ)+(50/3 : ℝ)*Real.exp (1/2))*U*v)
  have hc1 : c1 ≤ K41 L U A := bpPertA_duR_K41 hL.le hU hA hv hv1 (mul_nonneg hv hs) hvs
  have hc2 : c2 ≤ K42 L U := bpPertA_duR_K42 hL.le hU.le hv hv1
  have heq : (L/2)*(
      (16*Real.sqrt (2*A)*M1 L/(L*U)*s*|lam| *H)*v^(p+3)/5 +
      (200*lam^2*gamma)*v^(2*p+3)/7 +
      (2100*Real.sqrt L*U*Real.sqrt (2*A)*|lam| *H)*v^(p+2)/4 +
      (100*U*lam^2*gamma)*v^(2*p+2)/6 +
      (16*Real.exp (1/2)*Real.sqrt (2*A)*M1 L/L*s*|lam| *H)*v^(p+2)/4 +
      (200*Real.exp (1/2)*U*lam^2*gamma)*v^(2*p+2)/6) =
      c1*|lam| *v^(p+1)*H + c2*lam^2*v^(2*p+1)*gamma := by
    dsimp [c1,c2,M1]
    rw [radius_L_three_halves hL.le]
    simp only [show p+3 = (p+1)+2 by omega,
      show p+2 = (p+1)+1 by omega,
      show 2*p+3 = (2*p+1)+2 by omega,
      show 2*p+2 = (2*p+1)+1 by omega,pow_add,pow_one]
    field_simp
    <;> ring
  rw [heq] at hi'
  have h1 := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ |lam| *v^(p+1)*H by positivity)
  have h2 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ lam^2*v^(2*p+1)*gamma by positivity)
  nlinarith only [hi',h1,h2]

end CriticalCollapse.BpChainB
