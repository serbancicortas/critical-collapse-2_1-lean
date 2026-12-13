module

public import CriticalCollapse.Proofs.Rij276.SqrtCalculus

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull Cont180 Rij276

/-- Graph node C2PHI-MAIN, equation (2.8.1) (C2PHI-I L376–383):
the actual second outgoing derivative of sqrt(r)*f at positive radius,
with every derivative within the original domain. -/
theorem sqrtProduct_secondV {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) :
    partialV D (partialV D (fun q => Real.sqrt (r q)*f q)) p =
      Real.sqrt (r p)*partialV D (partialV D f) p +
      (partialV D r p*partialV D f p+partialV D r p*partialV D f p)/(2*Real.sqrt (r p)) +
      f p*(partialV D (partialV D r) p/(2*Real.sqrt (r p)) -
        partialV D r p*partialV D r p/(4*(Real.sqrt (r p))^3)) := by
  let S := fun q => Real.sqrt (r q)
  let A := fun q => partialV D r q/(2*S q)
  have dr := hr.differentiableOn (by norm_num) p hp
  have df := hf.differentiableOn (by norm_num) p hp
  have dS : DifferentiableWithinAt ℝ S D p := dr.sqrt hrp.ne'
  have drv := differentiableWithinAt_partialV hr hD hp
  have dfv := differentiableWithinAt_partialV hf hD hp
  have hSp : S p ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have dA : DifferentiableWithinAt ℝ A D p := dwa_div drv (dS.const_mul 2) (mul_ne_zero (by norm_num) hSp)
  have eV (q : ℝ × ℝ) (hq : q ∈ D) (hrq : r q ≠ 0) :
      partialV D (fun z => S z*f z) q = A q*f q+S q*partialV D f q := by
    rw [partialV_mul (hD q hq) ((hr.differentiableOn (by norm_num) q hq).sqrt hrq)
      (hf.differentiableOn (by norm_num) q hq),partialV_sqrt (hD q hq)
      (hr.differentiableOn (by norm_num) q hq) hrq]
  have he : (partialV D (fun q => S q*f q)) =ᶠ[𝓝[D] p]
      (fun q => A q*f q+S q*partialV D f q) := by
    filter_upwards [self_mem_nhdsWithin,(hr.continuousOn p hp).eventually_const_lt hrp] with q hq hpos
    exact eV q hq hpos.ne'
  have eU : partialV D (partialV D (fun q => S q*f q)) p =
      partialV D (fun q => A q*f q+S q*partialV D f q) p := by
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (he.fderivWithin_eq_of_mem hp)
  have eS : partialV D S p = partialV D r p/(2*S p) := partialV_sqrt (hD p hp) dr hrp.ne'
  have eA : partialV D A p = partialV D (partialV D r) p/(2*S p) -
      partialV D r p*partialV D r p/(4*(S p)^3) := by
    rw [show A = (fun q => partialV D r q/(2*S q)) from rfl,
      partialV_div' (hD p hp) (mul_ne_zero (by norm_num) hSp) drv (dS.const_mul 2),
      GT03.partialV_const_mul 2 (hD p hp) dS,eS]
    field_simp
    ring
  rw [eU,partialV_add (f := fun q => A q*f q) (g := fun q => S q*partialV D f q) (hD p hp) (dA.mul df) (dS.mul dfv),
    partialV_mul (hD p hp) dA df,partialV_mul (hD p hp) dS dfv,eA,eS]
  dsimp only [A,S]
  ring

end CriticalCollapse.Ria279
