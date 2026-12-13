module

public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial

@[expose] public section
namespace CriticalCollapse.RrChainB
open NCData

/-- Graph node RR-64-A (B1), RR-64A-CLOSE §2.2. Evaluate the actual
approximate gamma and outgoing radius derivative on the perturbed curve.
The two gamma weights are related by the first landed curve identity. -/
theorem rr64A_curveApproximateGeometry {c Λ eps u A g ν : ℝ}
    (hΛ : Λ < 0) (hc : cEps c eps ≠ 0) (hu : u < 0) :
    let d := cEps c eps
    let x := d^2
    let α := alphaEps c eps
    let p := (u,vCurveEps c Λ eps u)
    let U := |u|
    let Y := |p.2|
    |g/((4/|Λ|)*U^(-α))-1| ≤ A*U^(2-α) →
    |ν-1/2| ≤ A*U^(2-α) →
    |g-gammaA d Λ p| ≤ (4/|Λ|)*A*U^(2-2*α) ∧
    |g-gammaA d Λ p| ≤ (4:ℝ)^(1/2-2*x)*A*(U^(x+2-α)*Y^(-x)) ∧
    |ν-dvRA d Λ p| ≤ (A+1/(2*(x+2)))*U^(2-α) := by
  intro d x α p U Y hG hR
  have hcurve : vCurveEps c Λ eps u = vCurve d Λ u := congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) u
  have hp : p = (u,vCurve d Λ u) := Prod.ext rfl hcurve
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hdx : 0 ≤ x := sq_nonneg _
  have hα : α = alphaC d := rfl
  obtain ⟨hG₁,hG₂⟩ := Rii295.gammaA_on_curveC hc hΛ hu
  have hGa₁ : gammaA d Λ p = (4:ℝ)^(1/2-2*x)*U^x*Y^(-x) := by
    change gammaA d Λ (u,vCurveEps c Λ eps u) =
      (4:ℝ)^(1/2-2*x)*U^x*|vCurveEps c Λ eps u|^(-x)
    rw [hcurve]
    exact hG₁
  have hGa₂ : gammaA d Λ p = (4/|Λ|)*U^(-α) := by
    rw [hp,hG₂,hα,div_eq_mul_inv]
  have hRa : dvRA d Λ p = 1/2+(1/(2*(x+2)))*U^(2-α) := by
    rw [hp,Rii295.dvRA_on_curveC hc hΛ.ne hu,hα]
  have hGa : 0 < gammaA d Λ p := by
    rw [hGa₂]
    exact mul_pos (div_pos (by norm_num) (abs_pos.mpr hΛ.ne)) (Real.rpow_pos_of_pos hU _)
  rw [← hGa₂,div_sub_one hGa.ne',abs_div,abs_of_pos hGa,div_le_iff₀ hGa] at hG
  have hw (a b : ℝ) : U^a*U^b = U^(a+b) := (Real.rpow_add hU a b).symm
  refine ⟨?_,?_,?_⟩
  · refine hG.trans_eq ?_
    rw [hGa₂]
    calc
      _ = (4/|Λ|)*A*(U^(2-α)*U^(-α)) := by ring
      _ = _ := by rw [hw]; congr 1; ring
  · refine hG.trans_eq ?_
    rw [hGa₁]
    calc
      _ = (4:ℝ)^(1/2-2*x)*A*((U^x*U^(2-α))*Y^(-x)) := by ring
      _ = _ := by rw [hw]; congr 2; ring
  · rw [hRa]
    calc
      _ ≤ |ν-1/2| + |(1/(2*(x+2)))*U^(2-α)| := by
        rw [← sub_sub]
        exact abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (show 0 ≤ (1/(2*(x+2)))*U^(2-α) by positivity),add_mul]
        exact add_le_add_left hR _

end CriticalCollapse.RrChainB
