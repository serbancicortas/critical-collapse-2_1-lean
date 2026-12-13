module

public import CriticalCollapse.Proofs.Ria279.C3PhiCalculusSix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull Cont180 Rij276

/-- Graph node RIB-C3PHI, P-G2 first group (RI-GAPS-B L260):
the exact second derivative of F/(2 sqrt(r)), using local C2 F
and source C2 radius, entirely within the original domain. -/
theorem ribC3phi_G1_identity6 {D : Set (ℝ × ℝ)} {r F : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p)
    (hF : ContDiffWithinAt ℝ 2 F D p) :
    let S := Real.sqrt (r p)
    partialV D (partialV D (fun q => F q/(2*Real.sqrt (r q)))) p =
      partialV D (partialV D F) p/(2*S)-partialV D F p*partialV D r p/(2*S^3)+
      F p*(3*(partialV D r p)^2/(8*S^5)-partialV D (partialV D r) p/(4*S^3)) := by
  intro Sp
  let S := fun q => Real.sqrt (r q)
  let A := fun q => partialV D F q/(2*S q)
  let B := fun q => F q*partialV D r q/(4*(S q)^3)
  have dr := hr.differentiableOn (by norm_num) p hp
  have drv := differentiableWithinAt_partialV hr hD hp
  have df := hF.differentiableWithinAt (by norm_num)
  have dfv : DifferentiableWithinAt ℝ (partialV D F) D p :=
    (hF.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hD (by norm_num) hp).differentiableWithinAt (by norm_num)
  have dS : DifferentiableWithinAt ℝ S D p := dr.sqrt hrp.ne'
  have hS : S p ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have dA : DifferentiableWithinAt ℝ A D p := dwa_div dfv (dS.const_mul 2) (mul_ne_zero (by norm_num) hS)
  have dB : DifferentiableWithinAt ℝ B D p := dwa_div (df.mul drv) ((dS.pow 3).const_mul 4)
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hS))
  have eS : partialV D S p = partialV D r p/(2*S p) := partialV_sqrt (hD p hp) dr hrp.ne'
  have eA : partialV D A p =
      (partialV D (partialV D F) p*(2*S p)-partialV D F p*(2*partialV D S p))/(2*S p)^2 := by
    rw [show A = (fun q => partialV D F q/(2*S q)) from rfl,
      partialV_div' (hD p hp) (mul_ne_zero (by norm_num) hS) dfv (dS.const_mul 2),
      GT03.partialV_const_mul 2 (hD p hp) dS]
  have eP : partialV D (fun q => (S q)^3) p = 3*(S p)^2*partialV D S p := by
    rw [partialV_comp_real (hD p hp) (hasDerivAt_pow 3 (S p)) dS]
    norm_num
  have eB : partialV D B p =
      ((partialV D F p*partialV D r p+F p*partialV D (partialV D r) p)*(4*(S p)^3)-
        F p*partialV D r p*(4*(3*(S p)^2*partialV D S p)))/(4*(S p)^3)^2 := by
    have eq := partialV_div' (hD p hp) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hS))
      (df.mul drv) ((dS.pow 3).const_mul 4)
    have em := partialV_mul (hD p hp) df drv
    have ec := GT03.partialV_const_mul 4 (hD p hp) (dS.pow 3)
    simp only [Pi.mul_def,Pi.pow_apply] at eq em ec
    rw [show S^3 = (fun q => (S q)^3) by funext q; exact Pi.pow_apply S 3 q] at ec
    rw [show B = (fun q => (F q*partialV D r q)/(4*(S q)^3)) from rfl,eq,em,ec,eP]
  have hnearF : ∀ᶠ q in 𝓝[D] p, ContDiffWithinAt ℝ 2 F D q := by
    simpa only [insert_eq_of_mem hp] using hF.eventually (by norm_num)
  have he : partialV D (fun q => F q/(2*S q)) =ᶠ[𝓝[D] p] (fun q => A q-B q) := by
    filter_upwards [self_mem_nhdsWithin,hnearF,(hr.continuousOn p hp).eventually_const_lt hrp] with q hq hqF hpos
    have dq := hr.differentiableOn (by norm_num) q hq
    have dsq : DifferentiableWithinAt ℝ S D q := dq.sqrt hpos.ne'
    have hsq : S q ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [partialV_div' (hD q hq) (mul_ne_zero (by norm_num) hsq)
      (hqF.differentiableWithinAt (by norm_num)) (dsq.const_mul 2),
      GT03.partialV_const_mul 2 (hD q hq) dsq,partialV_sqrt (hD q hq) dq hpos.ne']
    dsimp only [A,B,S]
    field_simp
    ring
  have ee := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (he.fderivWithin_eq_of_mem hp)
  change partialV D (partialV D (fun q => F q/(2*S q))) p = partialV D (fun q => A q-B q) p at ee
  rw [ee,partialV_sub (hD p hp) dA dB,eA,eB,eS]
  dsimp only [S,Sp]
  field_simp
  ring

end CriticalCollapse.Ria279
