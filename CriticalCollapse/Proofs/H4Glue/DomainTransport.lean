module

public import CriticalCollapse.Proofs.H4Glue.RegionIITransport
public import CriticalCollapse.Proofs.Bt233.Edges

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory

/-- Graph node H4-RII (H4-CHECK L165–171): the transport FTC on
an actual smooth solution domain, with no rectangular extension of the
Region II fields. The only geometry used is containment of the ray. -/
theorem h4Rii_domain_transport {D : Set (ℝ × ℝ)} {Λ u a V : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 5 Λ D Ω r φ)
    (hr : ∀ p ∈ D, 0 < r p) (hint : D ⊆ closure (interior D))
    (hua : u ≤ a) (hmap : ∀ x ∈ Icc u a, (x,V) ∈ D) :
    ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (u,V) =
      ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (a,V)+
        ∫ x in u..a, ((partialV D)^[3]
          (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (x,V) := by
  let F := fun p => Real.sqrt (r p)*partialV D φ p
  let S := fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p))
  have hD : UniqueDiffOn ℝ D := hsol.2.1
  have hr4 : ContDiffOn ℝ 4 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ5 : ContDiffOn ℝ 5 φ D := hsol.2.2.2.2.1
  have hsqrt : ContDiffOn ℝ 4 (fun p => Real.sqrt (r p)) D :=
    hr4.sqrt (fun p hp => (hr p hp).ne')
  have hF : ContDiffOn ℝ 4 F D :=
    hsqrt.mul (Calc.contDiffOn_partialV hD hφ5)
  have hS : ContDiffOn ℝ 3 S D :=
    ((Calc.contDiffOn_partialV hD hr4).mul
      (Calc.contDiffOn_partialU hD (hφ5.of_le (by norm_num)))).div
      (contDiffOn_const.mul (hsqrt.of_le (by norm_num)))
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hr p hp)).ne')
  have hF1 := Calc.contDiffOn_iterate_partialV hD 3 1 hF
  have hS0 := Calc.contDiffOn_iterate_partialV hD 3 0 hS
  have hFc : ContinuousOn (fun x => ((partialV D)^[3] F) (x,V)) (Icc u a) :=
    hF1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hSc : ContinuousOn (fun x => ((partialV D)^[3] S) (x,V)) (Icc u a) :=
    hS0.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have hd : ∀ x ∈ Ioo u a,
      HasDerivAt (fun x => ((partialV D)^[3] F) (x,V))
        (-((partialV D)^[3] S) (x,V)) x := by
    intro x hx
    have hline : HasDerivWithinAt (fun t : ℝ => (t,V)) (1,0) (Icc u a) x :=
      (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ V)
    have hh := (hF1.differentiableOn one_ne_zero (x,V)
      (hmap x ⟨hx.1.le,hx.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt x hline hmap
    change HasDerivWithinAt _ (partialU D ((partialV D)^[3] F) (x,V)) _ _ at hh
    rw [Trans.h4Trans_commuted hsol le_rfl hr hint (hmap x ⟨hx.1.le,hx.2.le⟩)] at hh
    exact hh.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hua hFc hd
    (hSc.neg.intervalIntegrable_of_Icc hua)
  rw [intervalIntegral.integral_neg] at hi
  change ((partialV D)^[3] F) (u,V) = _
  linarith only [hi]

/-- Graph node H4-RII (H4-CHECK L196–200): identify the frozen
third transport jet with the classical within-cone jet. This holds on
any nontrivial cone parameter set contained in the smooth domain. -/
theorem h4Rii_transport_trace {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {u x : ℝ} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hJ : UniqueDiffOn ℝ J)
    (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 4 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hmap : ∀ v ∈ J, (u,v) ∈ D) (hx : x ∈ J) :
    ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (u,x) =
      iteratedDerivWithin 3
        (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) J v) J x := by
  have hF : ContDiffOn ℝ 3 (fun p => Real.sqrt (r p)*partialV D φ p) D :=
    (hr.sqrt (fun p hp => (hrpos p hp).ne')).mul (Calc.contDiffOn_partialV hD hf)
  rw [Bt233.iterate_partialV_trace hJ hD hmap 3 hF x hx]
  apply iteratedDerivWithin_congr _ hx
  intro v hv
  have hd := Bt233.iterate_partialV_trace hJ hD hmap 1 (hf.of_le (by norm_num)) v hv
  simpa only [Function.iterate_one,iteratedDerivWithin_one] using
    congrArg (fun z => Real.sqrt (r (u,v))*z) hd

end CriticalCollapse.H4Glue
