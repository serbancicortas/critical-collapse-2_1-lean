module

public import CriticalCollapse.Proofs.MiscBGB.SourceEquations
public import CriticalCollapse.Proofs.NCData.DifferenceOperators

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 NCData

/-- IIF-GAM source identity (II-F-CLOSE section 5, equation (5.1)):
the actual difference operator on the common chart gives the same
bracket as the own-chart calculation. The difference multiplier
acts on the epsilon gamma, radius, and scalar derivatives according
to their derivative order. -/
theorem iifGam_common_chart_identity {n : ℕ} {Λ eps : ℝ}
    {D : Set (ℝ × ℝ)} {O r φ Oe re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Λ D O r φ)
    (hse : IsDoubleNullSolution 2 Λ D Oe re φe)
    (hp : p ∈ D) (hr : r p ≠ 0)
    (hv : 0 < partialV D r p) (hve : 0 < partialV D re p)
    (hmu : 0 < vEpsFactor n eps p.2) :
    let gamma := bondiGamma D O r
    let gammaE := bondiGamma D Oe re
    let P := differenceV D n eps φe (fun q => (1 - eps) * φ q) p
    let ve := vEpsFactor n eps p.2 * partialV D re p
    let kappa := (1 + (gammaE p / gamma p - 1)) * (1 + (re p - r p) / r p) *
      Real.exp (-(Real.log ve - Real.log (partialV D r p))) - 1
    let W := gamma p * r p / partialV D r p
    differenceV D n eps gammaE gamma p =
      W * (((1 + kappa) * (1 - eps) ^ 2 - 1) * (partialV D φ p) ^ 2 +
        (1 + kappa) * (2 * (1 - eps) * P * partialV D φ p + P ^ 2)) := by
  intro gamma gammaE P ve kappa W
  let mu := vEpsFactor n eps p.2
  have hphi : ContDiffOn ℝ 1 φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hP : P = mu * partialV D φe p - (1 - eps) * partialV D φ p := by
    unfold P differenceV
    rw [GT03.partialV_const_mul (1 - eps) (hs.2.1 p hp) (hphi.differentiableOn one_ne_zero p hp)]
  have hγ : gamma p ≠ 0 := div_ne_zero (hs.2.2.2.2.2.1 p hp).ne' hv.ne'
  change mu * partialV D gammaE p - partialV D gamma p = _
  rw [gamma_outgoing_equation hse hp hve.ne',gamma_outgoing_equation hs hp hv.ne',hP]
  have hmul : mu * (gammaE p * re p / partialV D re p * (partialV D φe p)^2) =
      gammaE p * re p / ve * (mu * partialV D φe p)^2 := by
    change _ = gammaE p * re p / (mu * partialV D re p) * (mu * partialV D φe p)^2
    field_simp [hmu.ne',hve.ne']
  rw [hmul]
  exact iifGam_factorization hγ hr hv (mul_pos hmu hve)

/-- IIF-GAM radial sign from IIF-R (II-F-CLOSE section 3.4):
provided the radius is positive, its exact mixed derivative difference
already forces the epsilon outgoing radius derivative to be positive.
The background and epsilon radius wave equations determine the sign
without interpreting the total logarithm as a positivity predicate. -/
theorem iifGam_radialSign_from_radiusIdentity {n : ℕ} {Λ eps : ℝ}
    {D : Set (ℝ × ℝ)} {O r φ Oe re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Λ D O r φ)
    (hse : IsDoubleNullSolution 2 Λ D Oe re φe)
    (hp : p ∈ D) (hi : p ∈ closure (interior D)) (hΛ : Λ ≠ 0)
    (hr : 0 < r p) (hre : 0 < re p) (hv : 0 < partialV D r p)
    (hmu : 0 < vEpsFactor n eps p.2)
    (hRadius :
      let g := bondiGamma D O r p
      let ge := bondiGamma D Oe re p
      let rv := partialV D r p
      let ve := vEpsFactor n eps p.2 * partialV D re p
      differenceV D n eps (partialU D re) (partialU D r) p =
        (Λ/2)*g*r p*rv*
          ((1+(ge/g-1))*(1+(re p-r p)/r p)*Real.exp (Real.log ve-Real.log rv)-1)) :
    0 < partialV D re p := by
  let g := bondiGamma D O r p
  let ge := bondiGamma D Oe re p
  let rv := partialV D r p
  let ve := vEpsFactor n eps p.2 * partialV D re p
  let μ := vEpsFactor n eps p.2
  let t := Real.exp (Real.log ve-Real.log rv)
  have hO := hs.2.2.2.2.2.1 p hp
  have hOe := hse.2.2.2.2.2.1 p hp
  have hg : 0 < g := div_pos hO hv
  have hgr : g * rv = O p := div_mul_cancel₀ _ hv.ne'
  have hWave {Ω R Φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution 2 Λ D Ω R Φ) :
      partialV D (partialU D R) p = Λ / 2 * Ω p * R p := by
    rw [← DoubleNull.partialU_partialV_comm
      (h.2.2.2.1.of_le (by norm_num)) h.2.1 hp hi]
    have he := (h.2.2.2.2.2.2 p hp).2.1
    linarith only [he]
  have hDiff : differenceV D n eps (partialU D re) (partialU D r) p =
      Λ/2 * (μ * Oe p * re p - O p * r p) := by
    unfold differenceV
    rw [hWave hse,hWave hs]
    change μ * (Λ/2*Oe p*re p) - Λ/2*O p*r p = _
    ring
  have heq : Λ/2*g*r p*rv*((1+(ge/g-1))*(1+(re p-r p)/r p)*t-1) =
      Λ/2*(ge*re p*(t*rv)-O p*r p) := by
    rw [← hgr]
    field_simp [hg.ne',hr.ne']
    ring
  change differenceV D n eps (partialU D re) (partialU D r) p =
    Λ/2*g*r p*rv*((1+(ge/g-1))*(1+(re p-r p)/r p)*t-1) at hRadius
  rw [hDiff,heq] at hRadius
  have hpos : 0 < ge * re p * (t*rv) := by
    have hEq := mul_left_cancel₀ (div_ne_zero hΛ (by norm_num)) hRadius
    have hh : μ*Oe p*re p = ge*re p*(t*rv) := by linarith only [hEq]
    rw [← hh]
    exact mul_pos (mul_pos hmu hOe) hre
  by_contra! hneg
  have hge0 : ge ≤ 0 := div_nonpos_of_nonneg_of_nonpos hOe.le hneg
  have ht : 0 < t := Real.exp_pos _
  exact (not_le_of_gt hpos) (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hge0 hre.le) (mul_pos ht hv).le)

end CriticalCollapse.MiscBGB
