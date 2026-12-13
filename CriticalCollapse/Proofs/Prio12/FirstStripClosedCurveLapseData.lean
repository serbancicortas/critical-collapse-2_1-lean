module

public import CriticalCollapse.Proofs.Prio12.FirstStripThetaCurve
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section

namespace CriticalCollapse.Prio12
open Set NCData DoubleNull Riixi300

/-- RR-64-B1 (RR-64-B §3.3, L.1582–1596). At a point of the closed
perturbed matching curve, transfer the Region I radius and scalar
derivative to the common solution and obtain the exact three curve
inputs for the lapse improvement. -/
theorem rr64b1_closedCurveLapseData {c Λ eps u C B Kmax : ℝ}
    {RI D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hu : u < 0) (hU1 : |u| ≤ 1)
    (hC : 0 ≤ C) (hK : curveCoeffEps c Λ eps ≤ Kmax)
    (hc : 3/4 ≤ (cEps c eps)^2) (hc1 : (cEps c eps)^2 ≤ 1)
    (hRI : RI ⊆ D) (hDiff : UniqueDiffOn ℝ RI)
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ) :
    let d := cEps c eps
    let α := alphaC d
    let v := vCurve d Λ u
    let z := (u,v)
    let A := max B (max C (8*(C+Real.sqrt Kmax)*(1+(C+Real.sqrt Kmax))^2+
      (C+Real.sqrt Kmax)*(2+(C+Real.sqrt Kmax))))
    let γ := Model2.renormLapse D Ω r
    let θ := Model2.renormDvPhi D r φ
    z ∈ RI → u ≤ v → 0 ≤ r z →
    |r z-(|u|-|v|)/2| ≤ C*|u|^3 →
    |partialV RI r z-1/2| ≤ C*|u|^(2-α) →
    C*|u|^(2-α) ≤ 1/4 →
    |partialV RI φ z-GarfExact.phiV d z| ≤ C*|u|^(1-α) →
    |Real.log (Ω z/partialV RI r z) -
      (Real.log 2-2*d^2*Real.log (4*Real.sqrt (|v|/|u|)))| ≤ B*|u|^(2-α) →
    abs (θ z^2*partialV D r z-d^2/|v|) ≤ A*(|u|^(2-α)*|v|^(-1:ℝ)) ∧
    |Real.log (γ z/(4*|Λ|⁻¹*|u|^(-α)))| ≤ A*|u|^(2-α) ∧
    |r z-(v-u)/2| ≤ A*|u|^3 := by
  intro d α v z A γ θ hz huv hr hRad hRv hSmall hPhi hLog
  have hd : 0 < d^2 := by dsimp [d]; linarith only [hc]
  have hcn := sq_pos_iff.mp hd
  have hv : v < 0 := xi_vCurve_neg_of_neg hcn hΛ hu
  have hvEq : vCurveEps c Λ eps u = v := congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) u
  have hrDiff := hSol.2.2.2.1.differentiableOn (by norm_num) z (hRI hz)
  have hφDiff := hSol.2.2.2.2.1.differentiableOn (by norm_num) z (hRI hz)
  have hrEq := (XiOde.partials_restrict hRI (hDiff z hz) hrDiff).2
  have hφEq := (XiOde.partials_restrict hRI (hDiff z hz) hφDiff).2
  have hSlope : 0 < partialV RI r z := by linarith only [(abs_le.mp (hRv.trans hSmall)).1]
  have hGamma : 0 < γ z := by
    change 0 < Ω z/partialV D r z
    rw [← hrEq]
    exact div_pos (hSol.2.2.2.2.2.1 z (hRI hz)) hSlope
  have hModel : 0 < 4*|Λ|⁻¹*|u|^(-α) :=
    mul_pos (mul_pos (by norm_num) (inv_pos.mpr (abs_pos.mpr hΛ.ne)))
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
  have hRatio : |v|/|u| = vCurve d Λ u/u := by
    rw [abs_of_neg hv,abs_of_neg hu,neg_div_neg_eq]
  have hLogModel :
      Real.log 2-2*d^2*Real.log (4*Real.sqrt (|v|/|u|)) =
        Real.log (4*|Λ|⁻¹*|u|^(-α)) := by
    rw [hRatio]
    exact curveC_log_gamma_exact hd hΛ hu
  have hL : |Real.log (γ z/(4*|Λ|⁻¹*|u|^(-α)))| ≤ B*|u|^(2-α) := by
    rw [Real.log_div hGamma.ne' hModel.ne']
    change |Real.log (Ω z/partialV D r z)-Real.log (4*|Λ|⁻¹*|u|^(-α))| ≤ _
    rwa [← hrEq, ← hLogModel]
  let M := C+Real.sqrt Kmax
  have hTheta : abs (θ z^2*partialV D r z-d^2/|v|) ≤
      (8*M*(1+M)^2+M*(2+M))*(|u|^(2-α)*|v|^(-1:ℝ)) := by
    have hPhi' : |partialV RI φ (u,vCurveEps c Λ eps u) -
        GarfExact.phiV d (u,vCurveEps c Λ eps u)| ≤ C*|u|^(1-α) := by
      rw [hvEq]
      exact hPhi
    have H := rr64A_matchingCurveTheta (eps := eps) (c := c) hΛ hu hU1 hr hc hc1 hC hK
      (hvEq.symm ▸ huv) (hvEq.symm ▸ hRad) hRv hSmall hPhi'
    change abs ((Real.sqrt (r z)*partialV D φ z/partialV D r z)^2*partialV D r z-d^2/|v|) ≤ _
    rw [← hrEq,← hφEq]
    rw [hvEq] at H
    simpa only [d, z, α, M, alphaEps, alphaC, div_eq_mul_inv, Real.rpow_neg_one, mul_assoc] using H
  have hAΘ : 8*M*(1+M)^2+M*(2+M) ≤ A := by
    dsimp [A,M]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hAB : B ≤ A := le_max_left _ _
  have hAC : C ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hRad' : |r z-(v-u)/2| ≤ C*|u|^3 := by
    simpa only [abs_of_neg hu,abs_of_neg hv,sub_neg_eq_add,sub_eq_add_neg,neg_neg,add_comm] using hRad
  exact ⟨hTheta.trans (mul_le_mul_of_nonneg_right hAΘ (by positivity)),
    hL.trans (mul_le_mul_of_nonneg_right hAB (by positivity)),
    hRad'.trans (mul_le_mul_of_nonneg_right hAC (by positivity))⟩

end CriticalCollapse.Prio12
