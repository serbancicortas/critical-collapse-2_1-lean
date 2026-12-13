module

public import CriticalCollapse.Proofs.J0c.SecondJet
public import CriticalCollapse.Proofs.RrChainB.DeltaSystem

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set J0c DoubleNull

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.1–2.2): every point of the
closed outward centre tube is accumulated by its interior. -/
theorem centreTube_closureInterior (C : RegularCentre) {s t : ℝ}
    (hs : s ∈ Icc C.a C.b) (ht : t ∈ Icc 0 C.h) :
    (s,s+t) ∈ closure (interior C.D) := by
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Icc C.a C.b ∧ p.2-p.1 ∈ Icc 0 C.h}
  let U : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo C.a C.b ∧ p.2-p.1 ∈ Ioo 0 C.h}
  have hTD : T ⊆ C.D := by
    intro p hp
    simpa using C.segment p.1 hp.1 (p.2-p.1) hp.2
  have hcv : Convex ℝ T :=
    ((convex_Icc C.a C.b).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
      ((convex_Icc 0 C.h).linear_preimage
        ((LinearMap.snd ℝ ℝ ℝ)-(LinearMap.fst ℝ ℝ ℝ)))
  have ho : IsOpen U :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_snd.sub continuous_fst))
  have hUT : U ⊆ T := fun _ hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,⟨hp.2.1.le,hp.2.2.le⟩⟩
  have hne : (interior T).Nonempty := by
    refine ⟨((C.a+C.b)/2,(C.a+C.b)/2+C.h/2), (interior_maximal hUT ho) ?_⟩
    dsimp [U]
    constructor <;> constructor <;> linarith [C.hab,C.hh]
  apply closure_mono (interior_mono hTD)
  rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
  apply subset_closure
  exact ⟨hs,by simpa using ht⟩

/-- Graph node RR-63-DC2-J, Remark 2.2 (RR-63D-C2 L.181–190):
the transverse cubic jet satisfies phi_vvv=5 phi_uvv. The proof uses one
derivative of the scalar equation and a vanishing-factor derivative at the
centre, requiring C3 only. -/
theorem centreThird_transverse (C : RegularCentre)
    (hr : ContDiffOn ℝ 3 C.radius C.D) (hf : ContDiffOn ℝ 3 C.scalar C.D)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialV C.D (partialV C.D (partialV C.D C.scalar)) (s,s) =
      5*partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) := by
  let D := C.D
  let r := C.radius
  let f := C.scalar
  have hp := C.diagonal hs
  have hmaps : MapsTo (fun t : ℝ => (s,s+t)) (Icc 0 C.h) D := C.segment s hs
  have rv2 : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr C.unique
  have ru2 : ContDiffOn ℝ 2 (partialU D r) D := contDiffOn_partialU hr C.unique
  have fv2 : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV hf C.unique
  have fu2 : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU hf C.unique
  have fuv1 : ContDiffOn ℝ 1 (partialU D (partialV D f)) D := contDiffOn_partialU fv2 C.unique
  have fvv1 : ContDiffOn ℝ 1 (partialV D (partialV D f)) D := contDiffOn_partialV fv2 C.unique
  have ruv1 : ContDiffOn ℝ 1 (partialU D (partialV D r)) D := contDiffOn_partialU rv2 C.unique
  have rvv1 : ContDiffOn ℝ 1 (partialV D (partialV D r)) D := contDiffOn_partialV rv2 C.unique
  have hcomm (t : ℝ) (ht : t ∈ Icc 0 C.h) :
      partialV D (partialU D r) (s,s+t) = partialU D (partialV D r) (s,s+t) ∧
      partialV D (partialU D f) (s,s+t) = partialU D (partialV D f) (s,s+t) := by
    have hq := C.segment s hs t ht
    have hqi := centreTube_closureInterior C hs ht
    exact ⟨(partialU_partialV_comm C.radiusC2 C.unique hq hqi).symm,
      (partialU_partialV_comm C.scalarC2 C.unique hq hqi).symm⟩
  have hfirst (q : ℝ × ℝ) (hq : q ∈ D) :
      2*partialV D r q*partialU D (partialV D f) q+
        2*r q*partialV D (partialU D (partialV D f)) q =
      -(partialV D (partialU D r) q*partialV D f q+
          partialU D r q*partialV D (partialV D f) q)-
        (partialV D (partialV D r) q*partialU D f q+
          partialV D r q*partialV D (partialU D f) q) := by
    have eqn : EqOn (fun p => 2*r p*partialU D (partialV D f) p)
        (fun p => -(partialU D r p*partialV D f p)-partialV D r p*partialU D f p) D :=
      C.waveScalar
    have deq := partialV_congr eqn hq
    have dr := hr.differentiableOn (by norm_num) q hq
    have dru := ru2.differentiableOn (by norm_num) q hq
    have drv := rv2.differentiableOn (by norm_num) q hq
    have dfu := fu2.differentiableOn (by norm_num) q hq
    have dfv := fv2.differentiableOn (by norm_num) q hq
    have dfuv := fuv1.differentiableOn (by norm_num) q hq
    have h2r : DifferentiableWithinAt ℝ (fun p => 2*r p) D q := dr.const_mul 2
    have hneg : partialV D (fun p => -(partialU D r p*partialV D f p)) q =
        -partialV D (fun p => partialU D r p*partialV D f p) q := by
      have H := fderivWithin_fun_neg (f := fun p => partialU D r p*partialV D f p)
        (C.unique q hq)
      exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) H
    rw [partialV_mul (C.unique q hq) h2r dfuv,
      GT03.partialV_const_mul 2 (C.unique q hq) dr,
      partialV_sub (f := fun p => -(partialU D r p*partialV D f p))
        (g := fun p => partialV D r p*partialU D f p)
        (C.unique q hq) (dru.mul dfv).neg (drv.mul dfu),
      hneg,
      partialV_mul (C.unique q hq) dru dfv,
      partialV_mul (C.unique q hq) drv dfu] at deq
    simpa only [mul_assoc] using deq
  have hfirst' : ∀ t ∈ Icc 0 C.h,
      3*partialV D r (s,s+t)*partialU D (partialV D f) (s,s+t)+
        2*r (s,s+t)*partialV D (partialU D (partialV D f)) (s,s+t) =
      -(partialU D (partialV D r) (s,s+t)*partialV D f (s,s+t)+
        partialU D r (s,s+t)*partialV D (partialV D f) (s,s+t))-
        partialV D (partialV D r) (s,s+t)*partialU D f (s,s+t) := by
    intro t ht
    have H := hfirst (s,s+t) (C.segment s hs t ht)
    rw [(hcomm t ht).1,(hcomm t ht).2] at H
    linarith only [H]
  have dr := hasDerivWithinAt_vertical (hr.differentiableOn (by norm_num) _ hp) hmaps
  have dru := hasDerivWithinAt_vertical (ru2.differentiableOn (by norm_num) _ hp) hmaps
  have drv := hasDerivWithinAt_vertical (rv2.differentiableOn (by norm_num) _ hp) hmaps
  have dfu := hasDerivWithinAt_vertical (fu2.differentiableOn (by norm_num) _ hp) hmaps
  have dfv := hasDerivWithinAt_vertical (fv2.differentiableOn (by norm_num) _ hp) hmaps
  have dfuv := hasDerivWithinAt_vertical (fuv1.differentiableOn (by norm_num) _ hp) hmaps
  have dfvv := hasDerivWithinAt_vertical (fvv1.differentiableOn (by norm_num) _ hp) hmaps
  have druv := hasDerivWithinAt_vertical (ruv1.differentiableOn (by norm_num) _ hp) hmaps
  have drvv := hasDerivWithinAt_vertical (rvv1.differentiableOn (by norm_num) _ hp) hmaps
  have fuv0 : ContinuousOn (partialV D (partialU D (partialV D f))) D :=
    (contDiffOn_partialV (n := 0) fuv1 C.unique).continuousOn
  have hc : ContinuousWithinAt (fun t : ℝ => partialV D (partialU D (partialV D f)) (s,s+t))
      (Icc 0 C.h) 0 := by
    have hf0 : ContinuousWithinAt (partialV D (partialU D (partialV D f))) D (s,s+0) := by
      simpa only [add_zero] using fuv0 (s,s) hp
    exact hf0.comp (f := fun t : ℝ => (s,s+t)) (by fun_prop) hmaps
  have dz := hasDerivWithinAt_mul_zero dr (by simpa using C.radiusZero s hs) hc
  have dl := ((drv.mul dfuv).const_mul 3).add (dz.const_mul 2)
  have dright := ((druv.mul dfv).add (dru.mul dfvv)).neg.sub (drvv.mul dfu)
  have dl' := dl.congr
    (f₁ := fun t : ℝ => -(partialU D (partialV D r) (s,s+t)*partialV D f (s,s+t)+
      partialU D r (s,s+t)*partialV D (partialV D f) (s,s+t))-
      partialV D (partialV D r) (s,s+t)*partialU D f (s,s+t))
    (fun t ht => by simpa only [Pi.add_apply, Pi.mul_apply, mul_assoc] using (hfirst' t ht).symm)
    (by simpa only [Pi.add_apply, Pi.mul_apply, mul_assoc] using (hfirst' 0 ⟨le_rfl,C.hh.le⟩).symm)
  have deq := (uniqueDiffOn_Icc C.hh 0 ⟨le_rfl,C.hh.le⟩).eq_deriv _ dl' dright
  simp only [add_zero] at deq
  obtain ⟨hruv,hrvv,_⟩ := rr63Dc2J0_radiusSecond C hs
  have hru := rr63Dc2J0_radiusU C hs
  have hrv := C.radiusV s hs
  have hfv := rr63Dc2J0_scalarFirst C hs
  have hrd := hasDerivWithinAt_diagonal (rvv1.differentiableOn (by norm_num) _ hp)
    (fun t ht => C.diagonal ht)
  have hrzero : HasDerivWithinAt
      (fun t => partialV D (partialV D r) (t,t)) 0 (Icc C.a C.b) s :=
    (hasDerivWithinAt_const s (Icc C.a C.b) 0).congr
      (fun t ht => (rr63Dc2J0_radiusSecond C ht).2.1)
      ((rr63Dc2J0_radiusSecond C hs).2.1)
  have hrr := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ hrd hrzero
  have hrc := partialU_partialV_comm rv2 C.unique hp (C.closureInterior hs)
  have hfc := partialU_partialV_comm fv2 C.unique hp (C.closureInterior hs)
  dsimp [D,r,f] at deq hrr hrc hfc
  have hru0 := (hcomm 0 ⟨le_rfl,C.hh.le⟩).1
  simp only [add_zero] at hru0
  rw [hru0] at deq
  rw [hruv,hrvv,hru,hrv,hfv] at deq
  rw [← hrc,← hfc] at deq
  linear_combination -2*deq+2*partialV C.D C.scalar (s,s)*hrr

/-- Graph node RR-63-DC2-J, Remark 2.2 (RR-63D-C2 L.181–190): all
four canonical third scalar jets have the universal ratio 5:1:1:5. -/
theorem centreThird_ratios (C : RegularCentre)
    (hr : ContDiffOn ℝ 3 C.radius C.D) (hf : ContDiffOn ℝ 3 C.scalar C.D)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialV C.D (partialV C.D (partialV C.D C.scalar)) (s,s) =
      5*partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) ∧
    partialU C.D (partialU C.D (partialV C.D C.scalar)) (s,s) =
      partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) ∧
    partialU C.D (partialU C.D (partialU C.D C.scalar)) (s,s) =
      5*partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) := by
  have hp := C.diagonal hs
  have hi := C.closureInterior hs
  have fv2 : ContDiffOn ℝ 2 (partialV C.D C.scalar) C.D := contDiffOn_partialV hf C.unique
  have fu2 : ContDiffOn ℝ 2 (partialU C.D C.scalar) C.D := contDiffOn_partialU hf C.unique
  have fuv1 : ContDiffOn ℝ 1 (partialU C.D (partialV C.D C.scalar)) C.D :=
    contDiffOn_partialU fv2 C.unique
  have fvu1 : ContDiffOn ℝ 1 (partialV C.D (partialU C.D C.scalar)) C.D :=
    contDiffOn_partialV fu2 C.unique
  have fvv1 : ContDiffOn ℝ 1 (partialV C.D (partialV C.D C.scalar)) C.D :=
    contDiffOn_partialV fv2 C.unique
  have fuu1 : ContDiffOn ℝ 1 (partialU C.D (partialU C.D C.scalar)) C.D :=
    contDiffOn_partialU fu2 C.unique
  have hcv := partialU_partialV_comm fv2 C.unique hp hi
  have hcu := partialU_partialV_comm fu2 C.unique hp hi
  have heq : EqOn (partialV C.D (partialU C.D C.scalar))
      (partialU C.D (partialV C.D C.scalar)) (interior C.D) := by
    intro q hq
    exact (partialU_partialV_comm C.scalarC2 C.unique (interior_subset hq)
      (subset_closure hq)).symm
  have hc := GT03.partialU_eq_of_eqOn_interior C.unique fvu1 fuv1 heq hp hi
  have hcUU : partialV C.D (partialU C.D (partialU C.D C.scalar)) (s,s) =
      partialU C.D (partialU C.D (partialV C.D C.scalar)) (s,s) := hcu.symm.trans hc
  have dUV := hasDerivWithinAt_diagonal (fuv1.differentiableOn (by norm_num) _ hp)
    (fun t ht => C.diagonal ht)
  have dVV := hasDerivWithinAt_diagonal (fvv1.differentiableOn (by norm_num) _ hp)
    (fun t ht => C.diagonal ht)
  have dUU := hasDerivWithinAt_diagonal (fuu1.differentiableOn (by norm_num) _ hp)
    (fun t ht => C.diagonal ht)
  have dVV' := (dUV.const_mul 3).congr
    (f₁ := fun t => partialV C.D (partialV C.D C.scalar) (t,t))
    (fun t ht => (rr63Dc2J0_scalarRatios C ht).1) (rr63Dc2J0_scalarRatios C hs).1
  have dUU' := (dUV.const_mul 3).congr
    (f₁ := fun t => partialU C.D (partialU C.D C.scalar) (t,t))
    (fun t ht => (rr63Dc2J0_scalarRatios C ht).2) (rr63Dc2J0_scalarRatios C hs).2
  have hVV := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ dVV dVV'
  have hUU := (uniqueDiffOn_Icc C.hab s hs).eq_deriv _ dUU dUU'
  have ht := centreThird_transverse C hr hf hs
  rw [← hcv] at hVV hUU
  rw [hcUU] at hUU
  exact ⟨ht,by linarith only [hVV,ht],by linarith only [hVV,hUU,ht]⟩

/-- Graph node RR-63-DC2-J, Remark 2.2 (RR-63D-C2 L.181–190):
the third centre jet is linear in the third derivative of its trace, with
coefficients 5/16,1/16,1/16,5/16, including both endpoints. -/
theorem centreThird_jet (C : RegularCentre)
    (hr : ContDiffOn ℝ 3 C.radius C.D) (hf : ContDiffOn ℝ 3 C.scalar C.D)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    let g3 := iteratedDerivWithin 3 C.trace (Icc C.a C.b) s
    partialV C.D (partialV C.D (partialV C.D C.scalar)) (s,s) = 5*g3/16 ∧
    partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) = g3/16 ∧
    partialU C.D (partialU C.D (partialV C.D C.scalar)) (s,s) = g3/16 ∧
    partialU C.D (partialU C.D (partialU C.D C.scalar)) (s,s) = 5*g3/16 := by
  dsimp only
  have hp := C.diagonal hs
  have fv2 : ContDiffOn ℝ 2 (partialV C.D C.scalar) C.D := contDiffOn_partialV hf C.unique
  have fuv1 : ContDiffOn ℝ 1 (partialU C.D (partialV C.D C.scalar)) C.D :=
    contDiffOn_partialU fv2 C.unique
  have hd := hasDerivWithinAt_diagonal (fuv1.differentiableOn (by norm_num) _ hp)
    (fun t ht => C.diagonal ht)
  have hd' := (hd.const_mul 8).congr
    (f₁ := fun t => iteratedDerivWithin 2 C.trace (Icc C.a C.b) t)
    (fun t ht => by
      have H := (rr63Dc2J0_scalarSecondJet C ht).1
      simp only [show (2 : ℕ) = 1+1 by rfl, iteratedDerivWithin_succ,
        iteratedDerivWithin_zero] at ⊢
      linarith only [H])
    (by
      have H := (rr63Dc2J0_scalarSecondJet C hs).1
      simp only [show (2 : ℕ) = 1+1 by rfl, iteratedDerivWithin_succ,
        iteratedDerivWithin_zero] at ⊢
      linarith only [H])
  have hg := hd'.derivWithin (uniqueDiffOn_Icc C.hab s hs)
  have hc := partialU_partialV_comm fv2 C.unique hp (C.closureInterior hs)
  obtain ⟨hVVV,hUUV,hUUU⟩ := centreThird_ratios C hr hf hs
  rw [← hc,hUUV] at hg
  have hg3 : iteratedDerivWithin 3 C.trace (Icc C.a C.b) s =
      16*partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) := by
    rw [show (3 : ℕ) = 2+1 by rfl, iteratedDerivWithin_succ]
    linarith only [hg]
  exact ⟨by linarith only [hg3,hVVV],by linarith only [hg3],
    by linarith only [hg3,hUUV],by linarith only [hg3,hUUU]⟩

end CriticalCollapse.RrChainB
