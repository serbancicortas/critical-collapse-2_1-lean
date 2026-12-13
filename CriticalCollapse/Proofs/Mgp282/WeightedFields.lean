module

public import CriticalCollapse.Proofs.Mgp282.Weights
public import CriticalCollapse.Proofs.Mgp282.StepBCalculus

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Cont180 Mixed204

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L609): Ψ is C¹ within the
domain away from zero radius, using the established C¹ radial derivative of w. -/
lemma psi_contDiffOn_one {U : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}
    (hr : ∀ q ∈ U, 0 < q.2) (hw : ContDiffOn ℝ 1 (partialV U w) U) :
    ContDiffOn ℝ 1 (psi U w) U :=
  (contDiffOn_snd.rpow_const_of_ne (fun q hq => (hr q hq).ne')).mul hw

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L611–621): a weighted first
radial flux derivative splits into gamma-bar times the Ψ jet and the
classical correction `(∂_rγ̄-γ̄/(2r))Ψ`. -/
lemma weighted_flux {U : Set (ℝ × ℝ)} {gb w : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) (hr : 0 < q.2)
    (hg : DifferentiableWithinAt ℝ gb U q)
    (hw : DifferentiableWithinAt ℝ (partialV U w) U q) :
    Real.sqrt q.2 * partialV U (fun p => p.2 * gb p * partialV U w p) q =
      gb q * partialV U (psi U w) q +
        (partialV U gb q - gb q / (2 * q.2)) * psi U w q := by
  rw [radial_flux hu hg hw, psi_partialV_sqrt hu hr hw]
  unfold psi
  rw [power_threeHalves hr]
  field_simp
  ring

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L615–621): derivative of the
classical correction, using only two derivatives of gamma-bar and one of Ψ. -/
lemma weighted_correction_partialV {U : Set (ℝ × ℝ)} {gb p : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) (hr : 0 < q.2)
    (hg : DifferentiableWithinAt ℝ gb U q)
    (hgr : DifferentiableWithinAt ℝ (partialV U gb) U q)
    (hp : DifferentiableWithinAt ℝ p U q) :
    partialV U (fun t => (partialV U gb t - gb t / (2 * t.2)) * p t) q =
      (partialV U (partialV U gb) q - partialV U gb q / (2 * q.2) + gb q / (2 * q.2 ^ 2)) * p q +
      (partialV U gb q - gb q / (2 * q.2)) * partialV U p q := by
  have dr : DifferentiableWithinAt ℝ (fun t : ℝ × ℝ => t.2) U q := differentiableWithinAt_snd
  have d2r : DifferentiableWithinAt ℝ (fun t : ℝ × ℝ => 2 * t.2) U q := dr.const_mul 2
  have hden : 2 * q.2 ≠ 0 := mul_ne_zero (by norm_num) hr.ne'
  have hdiv : DifferentiableWithinAt ℝ (fun t => gb t / (2 * t.2)) U q :=
    dwa_div hg d2r hden
  rw [DoubleNull.partialV_mul (f := fun t => partialV U gb t - gb t / (2 * t.2)) hu (hgr.sub hdiv) hp,
    DoubleNull.partialV_sub (g := fun t => gb t / (2 * t.2)) hu hgr hdiv,
    partialV_div' hu hden hg d2r,
    partialV_const_mul' hu dr, radial_partialV hu]
  field_simp
  ring

/-- Graph node MG-PSI-REG#stepCD (MASS-GAP L615–625): the classical
correction after multiplying by sqrt(r); this is the potential term in
Step D before the geometric equation is substituted. -/
lemma weighted_flux_error {U : Set (ℝ × ℝ)} {gb w : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hu : UniqueDiffWithinAt ℝ U q) (hr : 0 < q.2)
    (hg : DifferentiableWithinAt ℝ gb U q)
    (hgr : DifferentiableWithinAt ℝ (partialV U gb) U q)
    (hw : DifferentiableWithinAt ℝ (partialV U w) U q) :
    partialV U (fun t => (partialV U gb t - gb t / (2 * t.2)) * psi U w t) q -
      (1 / (2 * Real.sqrt q.2)) * partialV U (fun t => t.2 * gb t * partialV U w t) q =
    (partialV U gb q - gb q / q.2) * partialV U (psi U w) q +
      (partialV U (partialV U gb) q - partialV U gb q / q.2 +
        3 * gb q / (4 * q.2 ^ 2)) * psi U w q := by
  have hp : DifferentiableWithinAt ℝ (psi U w) U q :=
    (differentiableWithinAt_snd.rpow_const (Or.inr (by norm_num))).mul hw
  rw [weighted_correction_partialV hu hr hg hgr hp, radial_flux hu hg hw,
    psi_partialV_sqrt hu hr hw]
  unfold psi
  rw [power_threeHalves hr]
  have hs : (Real.sqrt q.2) ^ 2 = q.2 := Real.sq_sqrt hr.le
  have hs0 : Real.sqrt q.2 ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  field_simp
  rw [hs]
  ring

end CriticalCollapse.Mgp282
