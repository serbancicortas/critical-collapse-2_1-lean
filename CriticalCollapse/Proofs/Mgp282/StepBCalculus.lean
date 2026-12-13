module

public import CriticalCollapse.Proofs.Mgp282.Calculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Cont180 Mixed204

/-- Graph node MG-PSI-REG#stepB (MASS-GAP L590–599): the classical
radial divergence of the wave flux, expanded by the product rule. -/
lemma radial_flux {U : Set (ℝ × ℝ)} {g f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) (hg : DifferentiableWithinAt ℝ g U q)
    (hf : DifferentiableWithinAt ℝ f U q) :
    partialV U (fun p => p.2 * g p * f p) q =
      g q * f q + q.2 * partialV U g q * f q + q.2 * g q * partialV U f q := by
  rw [DoubleNull.partialV_mul (f := fun p => p.2 * g p) hu (differentiableWithinAt_snd.mul hg) hf,
    DoubleNull.partialV_mul hu differentiableWithinAt_snd hg, radial_partialV hu]
  ring

/-- Graph node MG-PSI-REG#stepB (MASS-GAP L590–599): differentiate the
expanded wave equation in Bondi time and use the established mixed identities.
This is a calculus intermediate; all identities are discharged by the model theorem. -/
lemma wave_timeDerivative {U : Set (ℝ × ℝ)} {gb X w : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hg : ContDiffOn ℝ 2 gb U)
    (hX : DifferentiableOn ℝ X U) (hw : DifferentiableOn ℝ w U)
    (hXr : DifferentiableOn ℝ (partialV U X) U)
    (hwr : DifferentiableOn ℝ (partialV U w) U)
    (hXu : ∀ q ∈ U, partialU U X q = partialV U w q)
    (hXru : ∀ q ∈ U, partialU U (partialV U X) q = partialV U (partialV U w) q)
    (hguv : ∀ q ∈ U, partialU U (partialV U gb) q = partialV U (partialU U gb) q)
    (hWave : ∀ q ∈ U, 2 * q.2 * partialV U w q + w q -
      (gb q * X q + q.2 * partialV U gb q * X q + q.2 * gb q * partialV U X q) = 0) :
    ∀ q ∈ U, 2 * q.2 * partialU U (partialV U w) q + partialU U w q -
      partialV U (fun p => p.2 * gb p * partialV U w p) q -
      partialV U (fun p => sourceB U gb p * X p) q = 0 := by
  have hdg := hg.differentiableOn (by norm_num)
  have hdgu := (DoubleNull.contDiffOn_partialU (n := 1) hg hu).differentiableOn (by norm_num)
  have hdgr := (DoubleNull.contDiffOn_partialV (n := 1) hg hu).differentiableOn (by norm_num)
  intro q hq
  have h0 : partialU U (fun p => 2 * p.2 * partialV U w p + w p -
      (gb p * X p + p.2 * partialV U gb p * X p + p.2 * gb p * partialV U X p)) q = 0 := by
    rw [Calc.partialU_congr hWave hq]
    simp [partialU]
  have dr : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => p.2) U q := differentiableWithinAt_snd
  have dg := hdg q hq
  have dgu := hdgu q hq
  have dgr := hdgr q hq
  have dx := hX q hq
  have dw := hw q hq
  have dxr := hXr q hq
  have dwr := hwr q hq
  have d2r : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => 2 * p.2) U q := dr.const_mul 2
  have d2rw : DifferentiableWithinAt ℝ (fun p => 2 * p.2 * partialV U w p) U q := d2r.mul dwr
  have dSum : DifferentiableWithinAt ℝ
      (fun p => gb p * X p + p.2 * partialV U gb p * X p + p.2 * gb p * partialV U X p) U q :=
    ((dg.mul dx).add ((dr.mul dgr).mul dx)).add ((dr.mul dg).mul dxr)
  rw [DoubleNull.partialU_sub (f := fun p => 2 * p.2 * partialV U w p + w p) (hu q hq) (d2rw.add dw) dSum,
    DoubleNull.partialU_add (hu q hq) d2rw dw,
    DoubleNull.partialU_mul (hu q hq) d2r dwr,
    partialU_const_mul' (hu q hq) dr,
    DoubleNull.partialU_add (f := fun p => gb p * X p + p.2 * partialV U gb p * X p)
      (g := fun p => p.2 * gb p * partialV U X p) (hu q hq)
      ((dg.mul dx).add ((dr.mul dgr).mul dx)) ((dr.mul dg).mul dxr),
    DoubleNull.partialU_add (f := fun p => gb p * X p)
      (g := fun p => p.2 * partialV U gb p * X p) (hu q hq) (dg.mul dx) ((dr.mul dgr).mul dx),
    DoubleNull.partialU_mul (hu q hq) dg dx,
    DoubleNull.partialU_mul (f := fun p => p.2 * partialV U gb p) (hu q hq) (dr.mul dgr) dx,
    DoubleNull.partialU_mul (hu q hq) dr dgr,
    DoubleNull.partialU_mul (f := fun p => p.2 * gb p) (hu q hq) (dr.mul dg) dxr,
    DoubleNull.partialU_mul (hu q hq) dr dg,
    radial_partialU (hu q hq), hXu q hq, hXru q hq, hguv q hq] at h0
  rw [radial_flux (hu q hq) dg dwr,
    DoubleNull.partialV_mul (f := sourceB U gb) (hu q hq) (dr.mul dgu) dx,
    sourceB_partialV (hu q hq) dgu]
  change _ - _ - ((partialU U gb q + q.2 * partialV U (partialU U gb) q) * X q +
    q.2 * partialU U gb q * partialV U X q) = 0
  nlinarith only [h0]

end CriticalCollapse.Mgp282
