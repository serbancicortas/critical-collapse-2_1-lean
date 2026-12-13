module

public import CriticalCollapse.Proofs.Ria279.C3PhiHFirstFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull Cont180 Rij276

/-- Graph node RIB-C3PHI, P-G2 auxiliary H (RI-GAPS-B L262–264):
the actual second outgoing derivative of H=r^(-3/2) r_u r_v,
with the three singular terms collected and no fourth radius premise. -/
theorem ribC3phi_H_second5 {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) :
    let S := Real.sqrt (r p)
    partialV D (partialV D (fun q => partialU D r q*partialV D r q/(Real.sqrt (r q))^3)) p =
      (partialU D (partialV D (partialV D r)) p*partialV D r p+
        2*partialU D (partialV D r) p*partialV D (partialV D r) p+
        partialU D r p*partialV D (partialV D (partialV D r)) p)/S^3-
      3*partialU D (partialV D r) p*(partialV D r p)^2/S^5-
      9*partialU D r p*partialV D r p*partialV D (partialV D r) p/(2*S^5)+
      15*partialU D r p*(partialV D r p)^3/(4*S^7) := by
  intro Sp
  let S := fun q => Real.sqrt (r q)
  let A := fun q => partialU D (partialV D r) q*partialV D r q+
    partialU D r q*partialV D (partialV D r) q
  let B := fun q => 3*partialU D r q*(partialV D r q)^2
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hrv2 := contDiffOn_partialV (n := 2) hr hD
  have dr := hr.differentiableOn (by norm_num) p hp
  have dru := differentiableWithinAt_partialU hr2 hD hp
  have drv := differentiableWithinAt_partialV hr2 hD hp
  have druv := differentiableWithinAt_partialU hrv2 hD hp
  have drvv := differentiableWithinAt_partialV hrv2 hD hp
  have dS : DifferentiableWithinAt ℝ S D p := dr.sqrt hrp.ne'
  have hS : S p ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have dA : DifferentiableWithinAt ℝ A D p := (druv.mul drv).add (dru.mul drvv)
  have dB : DifferentiableWithinAt ℝ B D p := (dru.const_mul 3).mul (drv.pow 2)
  have eA : partialV D A p =
      partialU D (partialV D (partialV D r)) p*partialV D r p+
      2*partialU D (partialV D r) p*partialV D (partialV D r) p+
      partialU D r p*partialV D (partialV D (partialV D r)) p := by
    have ea := partialV_add (hD p hp) (druv.mul drv) (dru.mul drvv)
    simp only [Pi.mul_def] at ea
    rw [show A = (fun q => partialU D (partialV D r) q*partialV D r q+
      partialU D r q*partialV D (partialV D r) q) from rfl,
      ea,
      partialV_mul (hD p hp) druv drv,partialV_mul (hD p hp) dru drvv,
      ← partialU_partialV_comm hrv2 hD hp (hcl p hp),
      ← partialU_partialV_comm hr2 hD hp (hcl p hp)]
    ring
  have eB : partialV D B p = 3*partialU D (partialV D r) p*(partialV D r p)^2+
      6*partialU D r p*partialV D r p*partialV D (partialV D r) p := by
    have eb := partialV_mul (hD p hp) (dru.const_mul 3) (drv.pow 2)
    have eb2 := partialV_sq (hD p hp) drv
    have epow : (partialV D r)^2 = (fun q => (partialV D r q)^2) := by
      funext q
      exact Pi.pow_apply (partialV D r) 2 q
    rw [epow] at eb
    rw [show B = (fun q => (3*partialU D r q)*(partialV D r q)^2) from rfl,
      eb,
      GT03.partialV_const_mul 3 (hD p hp) dru,eb2,
      ← partialU_partialV_comm hr2 hD hp (hcl p hp)]
    ring
  have eS : partialV D S p = partialV D r p/(2*S p) := partialV_sqrt (hD p hp) dr hrp.ne'
  have ep3 : partialV D (fun q => (S q)^3) p = 3*(S p)^2*partialV D S p := by
    rw [partialV_comp_real (hD p hp) (hasDerivAt_pow 3 (S p)) dS]
    norm_num
  have ep5 : partialV D (fun q => (S q)^5) p = 5*(S p)^4*partialV D S p := by
    rw [partialV_comp_real (hD p hp) (hasDerivAt_pow 5 (S p)) dS]
    norm_num
  have eq3 : partialV D (fun q => A q/(S q)^3) p =
      (partialV D A p*(S p)^3-A p*partialV D (fun q => (S q)^3) p)/((S p)^3)^2 := by
    exact partialV_div' (hD p hp) (pow_ne_zero 3 hS) dA (dS.pow 3)
  have eq5 := partialV_div' (hD p hp) (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero 5 hS))
    dB ((dS.pow 5).const_mul 2)
  simp only [Pi.pow_apply] at eq5
  change partialV D (fun q => B q/(2*(S q)^5)) p = _ at eq5
  have ec5 : partialV D (fun q => 2*(S q)^5) p = 2*partialV D (fun q => (S q)^5) p :=
    GT03.partialV_const_mul 2 (hD p hp) (dS.pow 5)
  have he : partialV D (fun q => partialU D r q*partialV D r q/(S q)^3) =ᶠ[𝓝[D] p]
      (fun q => A q/(S q)^3-B q/(2*(S q)^5)) := by
    filter_upwards [self_mem_nhdsWithin,(hr.continuousOn p hp).eventually_const_lt hrp] with q hq hpos
    exact ribC3phi_H_first5 hD hr2 hq (hcl q hq) hpos
  have ee := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (he.fderivWithin_eq_of_mem hp)
  change partialV D (partialV D (fun q => partialU D r q*partialV D r q/(S q)^3)) p =
    partialV D (fun q => A q/(S q)^3-B q/(2*(S q)^5)) p at ee
  have esub := partialV_sub (hD p hp)
    (dwa_div dA (dS.pow 3) (pow_ne_zero 3 hS))
    (dwa_div dB ((dS.pow 5).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero 5 hS)))
  simp only [Pi.pow_apply] at esub
  rw [ee,esub,eq3,eq5,ec5,ep3,ep5,eS,eA,eB]
  dsimp only [A,B,S,Sp]
  field_simp
  ring

end CriticalCollapse.Ria279
