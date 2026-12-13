module

public import CriticalCollapse.Proofs.Mgp282.ScalarCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Cont180 Mixed204

/-- Graph node MG-S7-REG (MASS-GAP L354–357): the time derivative of
the classical first radial ψ jet, using only the listed mixed jets of X. -/
lemma scalarPsi_radial_time {U : Set (ℝ × ℝ)} {X : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hr : ∀ q ∈ U, 0 < q.2)
    (hX : DifferentiableOn ℝ X U) (hXr : DifferentiableOn ℝ (partialV U X) U)
    {q : ℝ × ℝ} (hq : q ∈ U) :
    partialU U (partialV U (scalarPsi X)) q =
      3 / 2 * Real.sqrt q.2 * partialU U X q +
        q.2 * Real.sqrt q.2 * partialU U (partialV U X) q := by
  have he : EqOn (partialV U (scalarPsi X))
      (fun q => 3 / 2 * Real.sqrt q.2 * X q + q.2 * Real.sqrt q.2 * partialV U X q) U :=
    fun q hq => scalarPsi_partialV (hu q hq) (hr q hq) (hX q hq)
  have ds : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => Real.sqrt q.2) U q :=
    differentiableWithinAt_snd.sqrt (hr q hq).ne'
  have dr : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => q.2) U q := differentiableWithinAt_snd
  rw [Calc.partialU_congr he hq,
    DoubleNull.partialU_add (f := fun q => 3 / 2 * Real.sqrt q.2 * X q)
      (g := fun q => q.2 * Real.sqrt q.2 * partialV U X q) (hu q hq)
      ((ds.const_mul _).mul (hX q hq)) ((dr.mul ds).mul (hXr q hq)),
    DoubleNull.partialU_mul (f := fun q => 3 / 2 * Real.sqrt q.2) (hu q hq) (ds.const_mul _) (hX q hq),
    partialU_const_mul' (hu q hq) ds,
    DoubleNull.partialU_mul (f := fun q => q.2 * Real.sqrt q.2) (hu q hq) (dr.mul ds) (hXr q hq),
    DoubleNull.partialU_mul (hu q hq) dr ds,
    radial_partialU (hu q hq), sqrt_partialU (hu q hq) (hr q hq)]
  ring

/-- Graph node MG-S7-REG (MASS-GAP L354–357): the second radial ψ jet
exists classically; the formula uses only the established second radial jet of X. -/
lemma scalarPsi_radial_two {U : Set (ℝ × ℝ)} {X : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hr : ∀ q ∈ U, 0 < q.2)
    (hX : DifferentiableOn ℝ X U) (hXr : DifferentiableOn ℝ (partialV U X) U)
    {q : ℝ × ℝ} (hq : q ∈ U) :
    partialV U (partialV U (scalarPsi X)) q =
      3 / (4 * Real.sqrt q.2) * X q + 3 * Real.sqrt q.2 * partialV U X q +
        q.2 * Real.sqrt q.2 * partialV U (partialV U X) q := by
  have he : EqOn (partialV U (scalarPsi X))
      (fun q => 3 / 2 * Real.sqrt q.2 * X q + q.2 * Real.sqrt q.2 * partialV U X q) U :=
    fun q hq => scalarPsi_partialV (hu q hq) (hr q hq) (hX q hq)
  have ds : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => Real.sqrt q.2) U q :=
    differentiableWithinAt_snd.sqrt (hr q hq).ne'
  have dr : DifferentiableWithinAt ℝ (fun q : ℝ × ℝ => q.2) U q := differentiableWithinAt_snd
  rw [Calc.partialV_congr he hq,
    DoubleNull.partialV_add (f := fun q => 3 / 2 * Real.sqrt q.2 * X q)
      (g := fun q => q.2 * Real.sqrt q.2 * partialV U X q) (hu q hq)
      ((ds.const_mul _).mul (hX q hq)) ((dr.mul ds).mul (hXr q hq)),
    DoubleNull.partialV_mul (f := fun q => 3 / 2 * Real.sqrt q.2) (hu q hq) (ds.const_mul _) (hX q hq),
    partialV_const_mul' (hu q hq) ds,
    DoubleNull.partialV_mul (f := fun q => q.2 * Real.sqrt q.2) (hu q hq) (dr.mul ds) (hXr q hq),
    DoubleNull.partialV_mul (hu q hq) dr ds,
    radial_partialV (hu q hq), sqrt_partialV (hu q hq) (hr q hq)]
  have hs := Real.sq_sqrt (hr q hq).le
  have hs0 := (Real.sqrt_pos.2 (hr q hq)).ne'
  field_simp
  nlinarith only [congrArg (fun t : ℝ => t * partialV U X q) hs]

/-- Graph node W2:identity-for-psi (MASS-GAP L367–371): the linear ψ
transport identity obtained from the classical radial wave identity.
All extra symbols in this calculus lemma are the source jets, and the
model theorem discharges their two mixed equalities. -/
lemma scalarPsi_transport {U : Set (ℝ × ℝ)} {gb X w : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hr : ∀ q ∈ U, 0 < q.2)
    (hX : DifferentiableOn ℝ X U) (hXr : DifferentiableOn ℝ (partialV U X) U)
    (hXu : ∀ q ∈ U, partialU U X q = partialV U w q)
    (hXru : ∀ q ∈ U, partialU U (partialV U X) q = partialV U (partialV U w) q)
    (hWave : ∀ q ∈ U, 2 * q.2 * partialV U (partialV U w) q + 3 * partialV U w q -
      (2 * partialV U gb q * X q + 2 * gb q * partialV U X q +
        q.2 * partialV U (partialV U gb) q * X q +
        2 * q.2 * partialV U gb q * partialV U X q +
        q.2 * gb q * partialV U (partialV U X) q) = 0) :
    ∀ q ∈ U, 2 * (partialU U (partialV U (scalarPsi X)) q -
      gb q / 2 * partialV U (partialV U (scalarPsi X)) q) +
      gb q / q.2 * partialV U (scalarPsi X) q -
      3 * gb q / (4 * q.2 ^ 2) * scalarPsi X q -
      2 * partialV U gb q * partialV U (scalarPsi X) q +
      (partialV U gb q / q.2 - partialV U (partialV U gb) q) * scalarPsi X q = 0 := by
  intro q hq
  rw [scalarPsi_radial_time hu hr hX hXr hq, scalarPsi_radial_two hu hr hX hXr hq,
    scalarPsi_partialV (hu q hq) (hr q hq) (hX q hq), hXu q hq, hXru q hq]
  unfold scalarPsi
  rw [power_threeHalves (hr q hq)]
  have hs : Real.sqrt q.2 ^ 2 = q.2 := Real.sq_sqrt (hr q hq).le
  have hr0 := (hr q hq).ne'
  have hs0 := (Real.sqrt_pos.2 (hr q hq)).ne'
  calc
    _ = Real.sqrt q.2 * (2 * q.2 * partialV U (partialV U w) q + 3 * partialV U w q -
      (2 * partialV U gb q * X q + 2 * gb q * partialV U X q +
        q.2 * partialV U (partialV U gb) q * X q +
        2 * q.2 * partialV U gb q * partialV U X q +
        q.2 * gb q * partialV U (partialV U X) q)) := by
      field_simp
      rw [hs]
      ring
    _ = 0 := by rw [hWave q hq, mul_zero]

end CriticalCollapse.Mgp282
