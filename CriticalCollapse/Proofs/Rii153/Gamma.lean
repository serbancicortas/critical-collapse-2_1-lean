module

public import CriticalCollapse.Proofs.RiiX2.Expanded
public import CriticalCollapse.Proofs.RiiX2.LogDerivative

@[expose] public section

namespace CriticalCollapse.Rii153

open Set MeasureTheory
open RiiX2

/-- The source approximate lapse, arXiv v1 L.1433–1434, with q=c².
The inverse C-curve is the landed `curveU` of RII-MAIN-GAPS §0 L.16.
This unfrozen carrier is the literal reciprocal integral formula. -/
noncomputable def gammaA (L q : ℝ) (p : ℝ × ℝ) : ℝ :=
  ((4 : ℝ) ^ (2 * q - 1 / 2) * (|p.2| ^ q / |p.1| ^ q) *
      Real.exp ((|curveU L q p.2| ^ (2 - regionAlpha q) - |p.1| ^ (2 - regionAlpha q)) /
        (2 - regionAlpha q)) -
    L / 4 * ∫ t in curveU L q p.2..p.1,
      (|t| ^ (q + 1) / |p.1| ^ q) *
        Real.exp ((|t| ^ (2 - regionAlpha q) - |p.1| ^ (2 - regionAlpha q)) /
          (2 - regionAlpha q)))⁻¹

/-- Graph node RII-GA (RII-MAIN-GAPS §3(i), L.100–109): the reciprocal
formula factors as |u|^(-q) exp(-|u|^β/β) G₀, with the correction that
this is the reciprocal of gamma, rather than gamma. -/
theorem riiGa_factor (L q u v : ℝ) :
    (gammaA L q (u,v))⁻¹ = |u| ^ (-q) *
      Real.exp (-(|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q))) *
        sourceG L q (fun _ => 0) v u := by
  have h := riiR42b_expandFactor (L := L) (q := q) (v := v) (u := u)
    (I := fun _ => 0)
  simpa only [gammaA, inv_inv, errorPrimitive, intervalIntegral.integral_zero,
    add_zero, sub_zero] using h.symm

/-- Graph node RII-GA (RII-MAIN-GAPS §3(i), arXiv v1 L.1433–1434):
the explicitly defined approximate lapse is positive throughout each source slice. -/
theorem riiGa_pos {L q u v : ℝ} (hL : 0 < L) (hq : 0 < q)
    (hv : v < 0) (hu : u ≤ curveU L q v) : 0 < gammaA L q (u,v) := by
  have hun : u < 0 := hu.trans_lt (curveU_neg hL hv)
  have hp : 0 < (gammaA L q (u,v))⁻¹ := by
    rw [riiGa_factor]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hun.ne) _)
      (Real.exp_pos _)) (riiR42b_sourceG_pos hL hq hv hu)
  exact inv_pos.mp hp

/-- Graph node P:main-proposition-region-ii#approx-gamma-a-formula
(arXiv v1 L.1433–1434): the displayed reciprocal formula, including its sign,
for the explicit source-defined approximate lapse. -/
theorem approxGammaAFormula {L q u v : ℝ} (_hL : 0 < L) (_hq : 0 < q)
    (_hv : v < 0) (_hu : u ≤ curveU L q v) :
    1 / gammaA L q (u,v) =
      (4 : ℝ) ^ (2 * q - 1 / 2) * (|v| ^ q / |u| ^ q) *
        Real.exp ((|curveU L q v| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
          (2 - regionAlpha q)) -
      L / 4 * ∫ t in curveU L q v..u,
        (|t| ^ (q + 1) / |u| ^ q) *
          Real.exp ((|t| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
            (2 - regionAlpha q)) := by
  simp only [gammaA, one_div, inv_inv]

/-- Graph node RII-GA (RII-MAIN-GAPS §3(iv), arXiv v1 L.1446–1448):
the source G₀ has the derivative of its upper endpoint integral.
No regularity of a solution beyond its source slice is assumed. -/
theorem riiGa_G_hasDerivAt {L q u v : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasDerivAt (sourceG L q (fun _ => 0) v)
      (-(L / 4) * (|u| ^ (q + 1) *
        Real.exp (|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q)))) u := by
  have hβ : 0 < 2 - regionAlpha q := sub_pos.mpr (regionAlpha_lt_two hq hq1)
  have hc : Continuous (solutionKernel q (regionAlpha q) (fun _ => 0) (curveU L q v)) := by
    change Continuous (fun u : ℝ => |u| ^ (q + 1) * Real.exp
      (|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q) + ∫ t in u..curveU L q v, (0 : ℝ)))
    simp only [intervalIntegral.integral_zero, add_zero]
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ q + 1)).comp continuous_abs).mul
      ((((Real.continuous_rpow_const hβ.le).comp continuous_abs).div_const _).rexp)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (curveU L q v) u) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  convert (hd.const_mul (L / 4)).const_sub
    ((4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q *
      Real.exp (|curveU L q v| ^ (2 - regionAlpha q) / (2 - regionAlpha q))) using 1
  · rfl
  · simp only [solutionKernel, errorPrimitive, intervalIntegral.integral_zero, add_zero]
    ring

/-- Graph node P:main-proposition-region-ii#approx-gamma-a-formula
(arXiv v1 L.1446–1448): the logarithmic derivative identity on the actual
negative-u source domain, with Lambda<0 and either scalar sign. -/
theorem approxGammaA_logDerivative {Λ q u v : ℝ} (hΛ : Λ < 0)
    (hq : 0 < q) (hq1 : q < 1) (hv : v < 0) (hu : u ≤ curveU |Λ| q v) :
    HasDerivAt (fun t => Real.log (sourceG |Λ| q (fun _ => 0) v t))
      (Λ / 4 * gammaA |Λ| q (u,v) * |u|) u := by
  have hG := riiR42b_sourceG_pos (I := fun _ => 0) (abs_pos.mpr hΛ.ne) hq hv hu
  have hun : u < 0 := hu.trans_lt (curveU_neg (abs_pos.mpr hΛ.ne) hv)
  have hp := riiGa_pos (abs_pos.mpr hΛ.ne) hq hv hu
  have hfac := riiGa_factor |Λ| q u v
  have he : Real.exp (|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q)) *
      Real.exp (-(|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q))) = 1 := by
    rw [← Real.exp_add]; simp
  have hpow : |u| ^ (q + 1) * |u| ^ (-q) = |u| := by
    rw [← Real.rpow_add (abs_pos.mpr hun.ne)]
    convert Real.rpow_one |u| using 1
    congr 1
    ring
  convert (riiGa_G_hasDerivAt (L := |Λ|) (u := u) (v := v) hq hq1).log hG.ne' using 1
  apply (eq_div_iff hG.ne').2
  have hmul : gammaA |Λ| q (u,v) *
      (|u| ^ (-q) * Real.exp (-(|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q))) *
        sourceG |Λ| q (fun _ => 0) v u) = 1 := by
    rw [← hfac]; exact mul_inv_cancel₀ hp.ne'
  have hpowexp : (|u| ^ (q + 1) *
      Real.exp (|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q))) *
      (|u| ^ (-q) * Real.exp (-(|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q)))) = |u| := by
    calc
      _ = (|u| ^ (q + 1) * |u| ^ (-q)) *
        (Real.exp (|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q)) *
          Real.exp (-(|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q)))) := by ring
      _ = |u| := by rw [hpow, he, mul_one]
  rw [show -(|Λ| / 4) = Λ / 4 by rw [abs_of_neg hΛ]; ring]
  linear_combination (Λ / 4 * (|u| ^ (q + 1) *
    Real.exp (|u| ^ (2 - regionAlpha q) / (2 - regionAlpha q)))) * hmul
    - (Λ / 4 * gammaA |Λ| q (u,v) * sourceG |Λ| q (fun _ => 0) v u) * hpowexp

/-- Graph node P:main-proposition-region-ii#approx-gamma-a-formula
(arXiv v1 L.1433–1448): both the closed reciprocal formula and the
logarithmic derivative identity, stated directly in their source order.
The derivative is within the negative-u chart, so it includes a curve
endpoint without imposing global regularity on an approximate solution. -/
theorem approxGammaAFormulaAndLog {Λ q u v : ℝ} (hΛ : Λ < 0)
    (hq : 0 < q) (hq1 : q < 1) (hv : v < 0) (hu : u ≤ curveU |Λ| q v) :
    (1 / gammaA |Λ| q (u,v) =
      (4 : ℝ) ^ (2 * q - 1 / 2) * (|v| ^ q / |u| ^ q) *
        Real.exp ((|curveU |Λ| q v| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
          (2 - regionAlpha q)) -
      |Λ| / 4 * ∫ t in curveU |Λ| q v..u,
        (|t| ^ (q + 1) / |u| ^ q) *
          Real.exp ((|t| ^ (2 - regionAlpha q) - |u| ^ (2 - regionAlpha q)) /
            (2 - regionAlpha q))) ∧
    (derivWithin (fun t => Real.log
      ((4 : ℝ) ^ (2 * q - 1 / 2) * |v| ^ q *
        Real.exp (|curveU |Λ| q v| ^ (2 - regionAlpha q) / (2 - regionAlpha q)) -
        |Λ| / 4 * ∫ x in curveU |Λ| q v..t,
          |x| ^ (q + 1) * Real.exp (|x| ^ (2 - regionAlpha q) / (2 - regionAlpha q))))
        (Iio 0) u = Λ / 4 * gammaA |Λ| q (u,v) * |u|) := by
  refine ⟨approxGammaAFormula (abs_pos.mpr hΛ.ne) hq hv hu, ?_⟩
  have h := (approxGammaA_logDerivative hΛ hq hq1 hv hu).hasDerivWithinAt
    |>.derivWithin (isOpen_Iio.uniqueDiffWithinAt
      (hu.trans_lt (curveU_neg (q := q) (abs_pos.mpr hΛ.ne) hv)))
  simpa only [sourceG,solutionKernel,errorPrimitive,intervalIntegral.integral_zero,add_zero] using h

/-- Graph node RII-GA (RII-MAIN-GAPS §3(iii), source L.1367–1378):
every normalized C¹ solution of the predecessor xi ODE has precisely
the explicit gamma formula. All regularity is within the source slice. -/
theorem riiGa_uniqueSlice {Λ q a v : ℝ} {xi : ℝ → ℝ}
    (hΛ : Λ < 0) (hq : 0 < q) (hq1 : q < 1) (hv : v < 0)
    (ha : a ≤ curveU |Λ| q v)
    (hxi : ContDiffOn ℝ 1 xi (Icc a (curveU |Λ| q v)))
    (hode : ∀ u ∈ Icc a (curveU |Λ| q v), HasDerivWithinAt xi
      (|u|⁻¹ * xi u * ((xi u - 1) * |u| ^ (2 - regionAlpha q) - q - regionAlpha q))
      (Icc a (curveU |Λ| q v)) u)
    (hC : xi (curveU |Λ| q v) = 1) :
    ∀ u ∈ Icc a (curveU |Λ| q v),
      xi u * curveGamma |Λ| (regionAlpha q) u = gammaA |Λ| q (u,v) := by
  have hGF : ∀ u ∈ Icc a (curveU |Λ| q v), HasDerivWithinAt xi
      (gfCoefficient q (regionAlpha q) (fun _ => 0) xi u * xi u)
      (Icc a (curveU |Λ| q v)) u := by
    intro u hu
    convert hode u hu using 1
    simp only [gfCoefficient,mul_zero,sub_zero]
    ring
  intro u hu
  have h := riiR42b_generalSolution hΛ hq hq1 hv ha continuousOn_const hxi hGF hC hu
  apply inv_injective
  simpa only [gammaA,inv_inv,errorPrimitive,intervalIntegral.integral_zero,add_zero,sub_zero] using h

end CriticalCollapse.Rii153
