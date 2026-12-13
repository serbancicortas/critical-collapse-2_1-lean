module

public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-D2 (RR-O2 §8.2): the second radial scalar is C1
on the genuine C3 solution domain. This uses the frozen within-domain
radial operator and includes its boundary traces. -/
theorem o2D2_secondRadialRegularity
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hrv : ∀ q ∈ D, partialV D r q ≠ 0) :
    ContDiffOn ℝ 1 (bondiRadial D r (bondiRadial D r φ)) D := by
  have h1 : ContDiffOn ℝ 2 (bondiRadial D r φ) D :=
    (contDiffOn_partialV (n := 2) hSol.2.2.2.2.1 hSol.2.1).div
      (contDiffOn_partialV (n := 2) (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1) hrv
  exact (contDiffOn_partialV (n := 1) h1 hSol.2.1).div
    (contDiffOn_partialV (n := 1) (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1) hrv

/-- Graph node O2-D2 (RR-O2 §8.2): the actual P2 and S2 coefficients
are continuous. No source-continuity assumption is needed in Duhamel. -/
theorem o2D2_transportContinuous
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hr : ∀ q ∈ D, r q ≠ 0) (hrv : ∀ q ∈ D, partialV D r q ≠ 0) :
    ContinuousOn (bondiSecondCoefficient Λ D Ω2 r) D ∧
      ContinuousOn (bondiSecondSource Λ D Ω2 r φ) D := by
  have hR := hSol.2.2.2.1.continuousOn
  have hO := hSol.2.2.1.continuousOn
  have hRV := (contDiffOn_partialV (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  have hRU := (contDiffOn_partialU (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  have hPV := (contDiffOn_partialV (n := 1)
    (hSol.2.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  have hPU := (contDiffOn_partialU (n := 1)
    (hSol.2.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn
  have hiR := hR.inv₀ hr
  have hiRV := hRV.inv₀ hrv
  constructor
  · change ContinuousOn (fun p => partialU D r p / (2 * r p) +
      Λ * (Ω2 p / partialV D r p) * r p) D
    simp only [div_eq_mul_inv, mul_inv_rev]
    fun_prop
  · have hθ := hPV.div hRV hrv
    have hγ := hO.div hRV hrv
    have hden2 : ∀ q ∈ D, 2 * r q ^ 2 ≠ 0 :=
      fun q hq => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr q hq))
    have hden4 : ∀ q ∈ D, 4 * r q ^ 2 ≠ 0 :=
      fun q hq => mul_ne_zero (by norm_num) (pow_ne_zero 2 (hr q hq))
    have hDP := ((hγ.const_mul (3 * Λ / 4)).add
      (((hγ.const_mul (Λ / 2)).mul (hR.pow 2)).mul (hθ.pow 2))).sub
        (hRU.div ((hR.pow 2).const_mul 2) hden2)
    exact ((hθ.neg.mul hDP).add
      (((hRU.mul hθ).add hPU).div ((hR.pow 2).const_mul 4) hden4)).add
        (hPU.div ((hR.pow 2).const_mul 2) hden2)

/-- Graph node O2-D2 (RR-O2 §8.2): exponentiating the actual logarithmic
primitive gives the precise square-root/squared-ratio kernel. -/
theorem o2D2_expLogKernel (r0 r1 d0 d1 : ℝ)
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hd0 : 0 < d0) (hd1 : 0 < d1) :
    Real.exp ((Real.log r1 / 2 + 2 * Real.log d1) -
        (Real.log r0 / 2 + 2 * Real.log d0)) =
      Real.sqrt (r1 / r0) * (d1 / d0) ^ 2 := by
  have hR := div_pos hr1 hr0
  have hd := div_pos hd1 hd0
  have hK : 0 < Real.sqrt (r1 / r0) * (d1 / d0) ^ 2 := by positivity
  rw [← Real.exp_log hK]
  congr 1
  rw [Real.log_mul (Real.sqrt_pos.mpr hR).ne' (pow_pos hd 2).ne',
    Real.log_sqrt hR.le, Real.log_pow, Real.log_div hr1.ne' hr0.ne',
    Real.log_div hd1.ne' hd0.ne']
  norm_num only [Nat.cast_ofNat]
  ring

/-- Graph node O2-D2 (RR-O2 §8.2): the terminal Duhamel formula for
the actual second radial scalar difference at fixed v. The ODE, primitive,
source continuity, and solution regularity are all derived from the two C3
solutions. The kernel has the source's exact direction and squared ratio. -/
theorem o2D2_solutionDuhamel
    {Λ a b v : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 3 Λ D Ω2e re φe)
    (hr : ∀ q ∈ D, 0 < r q) (hrv : ∀ q ∈ D, 0 < partialV D r q)
    (hre : ∀ q ∈ D, 0 < re q) (hrve : ∀ q ∈ D, 0 < partialV D re q)
    (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t, v) ∈ D)
    (hinterior : ∀ t ∈ Icc a b, (t, v) ∈ closure (interior D)) (ε : ℝ) :
    let Θ := bondiRadial D r (bondiRadial D r φ)
    let Θe := bondiRadial D re (bondiRadial D re φe)
    let Ψ := fun q => Θe q - (1 - ε) * Θ q
    let source := fun q =>
      (bondiSecondSource Λ D Ω2e re φe q - (1 - ε) * bondiSecondSource Λ D Ω2 r φ q) -
        (1 - ε) * (bondiSecondCoefficient Λ D Ω2e re q -
          bondiSecondCoefficient Λ D Ω2 r q) * Θ q
    Ψ (a, v) =
      (Real.sqrt (re (b, v) / re (a, v)) *
        (partialV D re (b, v) / partialV D re (a, v)) ^ 2) * Ψ (b, v) -
      ∫ t in a..b, (Real.sqrt (re (t, v) / re (a, v)) *
        (partialV D re (t, v) / partialV D re (a, v)) ^ 2) * source (t, v) := by
  intro Θ Θe Ψ source
  have hr0 := fun q hq => (hr q hq).ne'
  have hrv0 := fun q hq => (hrv q hq).ne'
  have hre0 := fun q hq => (hre q hq).ne'
  have hrve0 := fun q hq => (hrve q hq).ne'
  have hΘ := o2D2_secondRadialRegularity hSol hrv0
  have hΘe := o2D2_secondRadialRegularity hSole hrve0
  have hΨ : ContDiffOn ℝ 1 Ψ D := hΘe.sub (hΘ.const_smul (1 - ε))
  have hcoeff := o2D2_transportContinuous hSol hr0 hrv0
  have hcoeffe := o2D2_transportContinuous hSole hre0 hrve0
  have hsource : ContinuousOn source D :=
    (hcoeffe.2.sub (hcoeff.2.const_mul (1 - ε))).sub
      (((hcoeffe.1.sub hcoeff.1).const_mul (1 - ε)).mul hΘ.continuousOn)
  have hmap : MapsTo (fun t => (t, v)) (Icc a b) D := hseg
  have hline : ContinuousOn (fun t : ℝ => (t, v)) (Icc a b) := by fun_prop
  have hderiv {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f D) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => f (s, v)) (partialU D f (t, v)) (Icc a b) t := by
    have hl : HasDerivWithinAt (fun s : ℝ => (s, v)) ((1 : ℝ), (0 : ℝ)) (Icc a b) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v)
    exact (hf.differentiableOn (by norm_num) _ (hseg t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt
      t hl hmap
  have hΨderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => Ψ (s, v))
        (-bondiSecondCoefficient Λ D Ω2e re (t, v) * Ψ (t, v) + source (t, v))
        (Icc a b) t := by
    have hd := hderiv hΨ t ht
    rw [o2D2_differenceTransport hSol hSole hr0 hrv0 hre0 hrve0
      (hseg t ht) (hinterior t ht) ε] at hd
    convert hd using 1 <;> dsimp [source] <;> ring
  let H := fun t => Real.log (re (t, v)) / 2 + 2 * Real.log (partialV D re (t, v))
  have hRreg : ContDiffOn ℝ 2 re D := hSole.2.2.2.1.of_le (by norm_num)
  have hRVreg : ContDiffOn ℝ 1 (partialV D re) D := contDiffOn_partialV hRreg hSole.2.1
  have hRVderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => partialV D re (s, v))
        ((Λ / 2) * Model2.renormLapse D Ω2e re (t, v) * re (t, v) * partialV D re (t, v))
        (Icc a b) t := by
    have hw := (hSole.2.2.2.2.2.2 _ (hseg t ht)).2.1
    have heq : partialU D (partialV D re) (t, v) =
        (Λ / 2) * Model2.renormLapse D Ω2e re (t, v) * re (t, v) * partialV D re (t, v) := by
      unfold Model2.renormLapse
      field_simp [(hrve _ (hseg t ht)).ne']
      nlinarith only [hw]
    exact heq ▸ hderiv hRVreg t ht
  have hH (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt H (bondiSecondCoefficient Λ D Ω2e re (t, v)) (Icc a b) t :=
    o2D2_logPrimitive (hderiv (hRreg.of_le (by norm_num)) t ht)
      (hRVderiv t ht) (hre _ (hseg t ht)) (hrve _ (hseg t ht))
  have hduhamel := o2D2_duhamel hab hΨderiv hH (hsource.comp hline hmap)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hkernel (t : ℝ) (ht : t ∈ Icc a b) :
      Real.exp (H t - H a) = Real.sqrt (re (t, v) / re (a, v)) *
        (partialV D re (t, v) / partialV D re (a, v)) ^ 2 :=
    o2D2_expLogKernel _ _ _ _ (hre _ (hseg a ha)) (hre _ (hseg t ht))
      (hrve _ (hseg a ha)) (hrve _ (hseg t ht))
  rw [hkernel b hb] at hduhamel
  rw [hduhamel]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  dsimp only
  rw [hkernel t ht]

end CriticalCollapse.O2Chain
