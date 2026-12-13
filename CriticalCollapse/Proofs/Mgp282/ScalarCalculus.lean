module

public import CriticalCollapse.Proofs.Mgp282.Weights
public import CriticalCollapse.Proofs.Mgp282.StepBCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Cont180 Mixed204

/-- MASS-GAP L346: the lower-order weighted scalar `ψ = r^(3/2) X` on
an arbitrary Bondi domain; the landed Mgv242 carrier treats Δ_p only. -/
noncomputable def scalarPsi (X : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => q.2 ^ (3 / 2 : ℝ) * X q

/-- Graph node MG-S7-REG (MASS-GAP L354–357): the first radial jet of
ψ, written with square-root weights, is classical. -/
lemma scalarPsi_partialV {U : Set (ℝ × ℝ)} {X : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) (hr : 0 < q.2)
    (hX : DifferentiableWithinAt ℝ X U q) :
    partialV U (scalarPsi X) q = 3 / 2 * Real.sqrt q.2 * X q +
      q.2 * Real.sqrt q.2 * partialV U X q := by
  have hp := partialV_comp_real (h := fun x : ℝ => x ^ (3 / 2 : ℝ)) hu
    (Real.hasDerivAt_rpow_const (Or.inr (by norm_num))) differentiableWithinAt_snd
  rw [radial_partialV hu] at hp
  norm_num at hp
  unfold scalarPsi
  rw [DoubleNull.partialV_mul hu
    (differentiableWithinAt_snd.rpow_const (Or.inr (by norm_num))) hX, hp,
      ← Real.sqrt_eq_rpow, power_threeHalves hr]

/-- Graph node MG-S7-REG (MASS-GAP L354–357): the first radial jet of ψ
is C¹ within the off-centre Bondi domain, from the available C¹ jets of X. -/
lemma scalarPsi_partialV_C1 {U : Set (ℝ × ℝ)} {X : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hr : ∀ q ∈ U, 0 < q.2)
    (hX : ContDiffOn ℝ 1 X U) (hXr : ContDiffOn ℝ 1 (partialV U X) U) :
    ContDiffOn ℝ 1 (partialV U (scalarPsi X)) U := by
  have hs : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => Real.sqrt q.2) U :=
    contDiffOn_snd.sqrt (fun q hq => (hr q hq).ne')
  exact (((contDiffOn_const.mul hs).mul hX).add ((contDiffOn_snd.mul hs).mul hXr)).congr
    (fun q hq => scalarPsi_partialV (hu q hq) (hr q hq) (hX.differentiableOn (by norm_num) q hq))

/-- Graph node MG-H1#transport predecessor MG-S7-REG (MASS-GAP L354):
radially differentiating the classical wave equation gives the exact
second-jet wave identity used in the ψ transport calculation. -/
lemma wave_radialDerivative {U : Set (ℝ × ℝ)} {gb X w : ℝ × ℝ → ℝ}
    (hu : UniqueDiffOn ℝ U) (hg : DifferentiableOn ℝ gb U)
    (hgr : DifferentiableOn ℝ (partialV U gb) U)
    (hX : DifferentiableOn ℝ X U) (hXr : DifferentiableOn ℝ (partialV U X) U)
    (hw : DifferentiableOn ℝ w U) (hwr : DifferentiableOn ℝ (partialV U w) U)
    (hWave : ∀ q ∈ U, 2 * q.2 * partialV U w q + w q -
      (gb q * X q + q.2 * partialV U gb q * X q + q.2 * gb q * partialV U X q) = 0) :
    ∀ q ∈ U, 2 * q.2 * partialV U (partialV U w) q + 3 * partialV U w q -
      (2 * partialV U gb q * X q + 2 * gb q * partialV U X q +
        q.2 * partialV U (partialV U gb) q * X q +
        2 * q.2 * partialV U gb q * partialV U X q +
        q.2 * gb q * partialV U (partialV U X) q) = 0 := by
  intro q hq
  have hz : partialV U (fun p => 2 * p.2 * partialV U w p + w p -
      (gb p * X p + p.2 * partialV U gb p * X p + p.2 * gb p * partialV U X p)) q = 0 := by
    rw [Calc.partialV_congr hWave hq]
    simp [partialV]
  have dr : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => p.2) U q := differentiableWithinAt_snd
  have dg := hg q hq
  have dgr := hgr q hq
  have dx := hX q hq
  have dxr := hXr q hq
  have dw := hw q hq
  have dwr := hwr q hq
  have d2r : DifferentiableWithinAt ℝ (fun p : ℝ × ℝ => 2 * p.2) U q := dr.const_mul 2
  rw [DoubleNull.partialV_sub (f := fun p => 2 * p.2 * partialV U w p + w p)
      (g := fun p => gb p * X p + p.2 * partialV U gb p * X p + p.2 * gb p * partialV U X p)
      (hu q hq) ((d2r.mul dwr).add dw)
      (((dg.mul dx).add ((dr.mul dgr).mul dx)).add ((dr.mul dg).mul dxr)),
    DoubleNull.partialV_add (f := fun p => 2 * p.2 * partialV U w p) (hu q hq) (d2r.mul dwr) dw,
    DoubleNull.partialV_mul (hu q hq) d2r dwr,
    partialV_const_mul' (hu q hq) dr,
    DoubleNull.partialV_add (f := fun p => gb p * X p + p.2 * partialV U gb p * X p)
      (g := fun p => p.2 * gb p * partialV U X p) (hu q hq)
      ((dg.mul dx).add ((dr.mul dgr).mul dx)) ((dr.mul dg).mul dxr),
    DoubleNull.partialV_add (f := fun p => gb p * X p)
      (g := fun p => p.2 * partialV U gb p * X p) (hu q hq) (dg.mul dx) ((dr.mul dgr).mul dx),
    DoubleNull.partialV_mul (hu q hq) dg dx,
    DoubleNull.partialV_mul (f := fun p => p.2 * partialV U gb p) (hu q hq) (dr.mul dgr) dx,
    DoubleNull.partialV_mul (hu q hq) dr dgr,
    DoubleNull.partialV_mul (f := fun p => p.2 * gb p) (hu q hq) (dr.mul dg) dxr,
    DoubleNull.partialV_mul (hu q hq) dr dg, radial_partialV (hu q hq)] at hz
  nlinarith only [hz]

end CriticalCollapse.Mgp282
