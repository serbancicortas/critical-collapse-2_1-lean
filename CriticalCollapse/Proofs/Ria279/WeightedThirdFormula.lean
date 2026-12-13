module

public import CriticalCollapse.Proofs.Ria279.WeightedSecondFormula

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull Cont180 Rij276

/-- Graph node C2PHI-MAIN, E6 (C2PHI-I L335–369): the actual
third weighted scalar derivative, expanded at positive radius into the
transported second-scalar term and all lower product terms. -/
theorem c2phiMain_weightedThird_formula {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (hf : ContDiffOn ℝ 3 f D) {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) :
    let S := Real.sqrt (r p)
    partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p =
      partialU D (fun q => Real.sqrt (r q)*partialV D (partialV D f) q) p+
      (partialU D (partialV D r) p/S-partialV D r p*partialU D r p/(2*S^3))*partialV D f p+
      (partialV D r p/S)*partialU D (partialV D f) p+
      (partialV D (partialV D r) p/(2*S)-(partialV D r p)^2/(4*S^3))*partialU D f p+
      f p*(partialU D (partialV D (partialV D r)) p/(2*S)-
        partialV D (partialV D r) p*partialU D r p/(4*S^3)-
        partialV D r p*partialU D (partialV D r) p/(2*S^3)+
        3*(partialV D r p)^2*partialU D r p/(8*S^5)) := by
  intro Sp
  let S := fun q => Real.sqrt (r q)
  let A := fun q => partialV D r q/S q
  let B := fun q => partialV D (partialV D r) q/(2*S q)-(partialV D r q)^2/(4*(S q)^3)
  let C := partialV D (partialV D f)
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by norm_num)
  have dr := hr.differentiableOn (by norm_num) p hp
  have df := hf.differentiableOn (by norm_num) p hp
  have dS : DifferentiableWithinAt ℝ S D p := dr.sqrt hrp.ne'
  have drv := differentiableWithinAt_partialV hr2 hD hp
  have dfv := differentiableWithinAt_partialV hf2 hD hp
  have drvv := ((contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hr hD) hD).differentiableOn (by norm_num) p hp)
  have dC := ((contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hf hD) hD).differentiableOn (by norm_num) p hp)
  have hS : S p ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have dA : DifferentiableWithinAt ℝ A D p := dwa_div drv dS hS
  have dB : DifferentiableWithinAt ℝ B D p :=
    (dwa_div drvv (dS.const_mul 2) (mul_ne_zero (by norm_num) hS)).sub
      (dwa_div (drv.pow 2) ((dS.pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hS)))
  have eS : partialU D S p = partialU D r p/(2*S p) := partialU_sqrt (hD p hp) dr hrp.ne'
  have eS3 : partialU D (fun q => (S q)^3) p = 3*(S p)^2*partialU D S p := by
    rw [partialU_comp_real (hD p hp) (hasDerivAt_pow 3 (S p)) dS]
    norm_num
  have eA : partialU D A p = partialU D (partialV D r) p/S p-
      partialV D r p*partialU D r p/(2*(S p)^3) := by
    rw [show A = (fun q => partialV D r q/S q) from rfl,partialU_div' (hD p hp) hS drv dS,eS]
    field_simp
  have eB : partialU D B p = partialU D (partialV D (partialV D r)) p/(2*S p)-
      partialV D (partialV D r) p*partialU D r p/(4*(S p)^3)-
      partialV D r p*partialU D (partialV D r) p/(2*(S p)^3)+
      3*(partialV D r p)^2*partialU D r p/(8*(S p)^5) := by
    have esub := partialU_sub (hD p hp)
      (dwa_div drvv (dS.const_mul 2) (mul_ne_zero (by norm_num) hS))
      (dwa_div (drv.pow 2) ((dS.pow 3).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hS)))
    simp only [Pi.pow_apply] at esub
    have hd2 := partialU_div' (hD p hp) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hS))
      (drv.pow 2) ((dS.pow 3).const_mul 4)
    have ep2 : (partialV D r)^2 = (fun q => (partialV D r q)^2) := by
      funext q
      exact Pi.pow_apply (partialV D r) 2 q
    have ep3 : S^3 = (fun q => (S q)^3) := by
      funext q
      exact Pi.pow_apply S 3 q
    simp only [Pi.pow_apply] at hd2
    rw [ep2] at hd2
    have hc4 := GT03.partialU_const_mul 4 (hD p hp) (dS.pow 3)
    rw [ep3] at hc4
    rw [show B = (fun q => partialV D (partialV D r) q/(2*S q)-(partialV D r q)^2/(4*(S q)^3)) from rfl,esub,
      partialU_div' (hD p hp) (mul_ne_zero (by norm_num) hS) drvv (dS.const_mul 2),hd2,
      GT03.partialU_const_mul 2 (hD p hp) dS,hc4,partialU_sq (hD p hp) drv,eS3,eS]
    field_simp
    ring
  have ee (q : ℝ × ℝ) (hq : q ∈ D) (hrq : 0 < r q) :
      partialV D (partialV D (fun z => S z*f z)) q = S q*C q+A q*partialV D f q+B q*f q := by
    have hh := sqrtProduct_secondV hD hr2 hf2 hq hrq
    dsimp only [S,A,B,C] at hh ⊢
    rw [hh]
    field_simp
    ring
  have he : (partialV D (partialV D (fun q => S q*f q))) =ᶠ[𝓝[D] p]
      (fun q => S q*C q+A q*partialV D f q+B q*f q) := by
    filter_upwards [self_mem_nhdsWithin,(hr.continuousOn p hp).eventually_const_lt hrp] with q hq hpos
    exact ee q hq hpos
  have eU : partialU D (partialV D (partialV D (fun q => S q*f q))) p =
      partialU D (fun q => S q*C q+A q*partialV D f q+B q*f q) p :=
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1,0)) (he.fderivWithin_eq_of_mem hp)
  have hsum := partialU_add (hD p hp) ((dS.mul dC).add (dA.mul dfv)) (dB.mul df)
  have hsum2 := partialU_add (hD p hp) (dS.mul dC) (dA.mul dfv)
  have hm1 := partialU_mul (hD p hp) dA dfv
  have hm2 := partialU_mul (hD p hp) dB df
  simp only [Pi.add_def,Pi.mul_def] at hsum hsum2 hm1 hm2
  rw [eU,hsum,hsum2,hm1,hm2,eA,eB]
  dsimp only [S,A,B,C,Sp]
  ring

end CriticalCollapse.Ria279
