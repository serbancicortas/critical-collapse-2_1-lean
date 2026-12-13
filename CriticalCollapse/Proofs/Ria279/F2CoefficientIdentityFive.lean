module

public import CriticalCollapse.Proofs.Ria279.F2Quotient
public import CriticalCollapse.Proofs.Ria279.F2Products

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull GarfExact Cont180

/-- Graph node RIB-F2, local coefficient regularity (RI-GAPS-B L220–228):
the source P and Q are C2 within the domain at every point away from Gamma. -/
theorem ribF2_coefficient_regular {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hR : radius p ≠ 0) :
    ContDiffWithinAt ℝ 2 (scalarP D r) D p ∧ ContDiffWithinAt ℝ 2 (scalarQ D r) D p := by
  have hRG : ContDiffWithinAt ℝ 3 radius D p :=
    (show ContDiff ℝ 3 radius by unfold radius; fun_prop).contDiffWithinAt
  have hRG2 : ContDiffWithinAt ℝ 2 radius D p := hRG.of_le (by norm_num)
  have hr2 : ContDiffWithinAt ℝ 2 r D p := (hr p hp).of_le (by norm_num)
  have hH : ContDiffWithinAt ℝ 2 (fun q => (r q-radius q)/(2*radius q)) D p :=
    (hr2.sub hRG2).div (contDiffWithinAt_const.mul hRG2) (mul_ne_zero (by norm_num) hR)
  have hru := contDiffOn_partialU (n := 2) hr hD
  have hrv := contDiffOn_partialV (n := 2) hr hD
  exact ⟨hH.add ((hru p hp).add contDiffWithinAt_const),
    hH.sub ((hrv p hp).sub contDiffWithinAt_const)⟩

/-- Graph node RIB-F2, exact second coefficient derivatives in (2.4.2)
(RI-GAPS-B L224–228), with derivatives taken within the source domain. -/
theorem ribF2_coefficient_second {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) (hR : radius p ≠ 0) :
    let S := partialV D (partialV D r) p/(2*radius p)-
      (partialV D r p-1/2)/(2*(radius p)^2)+(r p-radius p)/(4*(radius p)^3)
    partialV D (partialV D (scalarP D r)) p = S+(Λ/2)*(r p*partialV D Ω p+Ω p*partialV D r p) ∧
    partialV D (partialV D (scalarQ D r)) p = S-partialV D (partialV D (partialV D r)) p := by
  intro S
  let H := fun q => (r q-radius q)/(2*radius q)
  have hr := hs.2.2.2.1
  have hRG' : ContDiffWithinAt ℝ 2 radius D p :=
    (show ContDiff ℝ 2 radius by unfold radius; fun_prop).contDiffWithinAt
  have hH : ContDiffWithinAt ℝ 2 H D p :=
    ((hr p hp).of_le (by norm_num) |>.sub hRG').div (contDiffWithinAt_const.mul hRG') (mul_ne_zero (by norm_num) hR)
  have dhv : DifferentiableWithinAt ℝ (partialV D H) D p :=
    (hH.fderivWithin_right_apply (m := 1) contDiffWithinAt_const hs.2.1 (by norm_num) hp).differentiableWithinAt (by norm_num)
  have hrv := contDiffOn_partialV (n := 2) hr hs.2.1
  have hru := contDiffOn_partialU (n := 2) hr hs.2.1
  have drvv := differentiableWithinAt_partialV hrv hs.2.1 hp
  have druv := differentiableWithinAt_partialV hru hs.2.1 hp
  have hnear := ((garfExact_radius_jet p).hasFDerivWithinAt (s := D)).continuousWithinAt.eventually_ne hR
  have eP : (partialV D (scalarP D r)) =ᶠ[𝓝[D] p]
      (fun q => partialV D H q+partialV D (partialU D r) q) := by
    filter_upwards [self_mem_nhdsWithin,hnear] with q hq hqR
    have dRG := (garfExact_radius_jet q).hasFDerivWithinAt (s := D) |>.differentiableWithinAt
    have dH := dwa_div ((hr.differentiableOn (by norm_num) q hq).sub dRG)
      (dRG.const_mul 2) (mul_ne_zero (by norm_num) hqR)
    change DifferentiableWithinAt ℝ H D q at dH
    change partialV D (fun z => H z+(partialU D r z+1/2)) q = _
    rw [partialV_add (hs.2.1 q hq) dH ((hru.differentiableOn (by norm_num) q hq).add_const (1/2)),partialV_add_const]
  have eQ : (partialV D (scalarQ D r)) =ᶠ[𝓝[D] p]
      (fun q => partialV D H q-partialV D (partialV D r) q) := by
    filter_upwards [self_mem_nhdsWithin,hnear] with q hq hqR
    have dRG := (garfExact_radius_jet q).hasFDerivWithinAt (s := D) |>.differentiableWithinAt
    have dH := dwa_div ((hr.differentiableOn (by norm_num) q hq).sub dRG)
      (dRG.const_mul 2) (mul_ne_zero (by norm_num) hqR)
    change DifferentiableWithinAt ℝ H D q at dH
    change partialV D (fun z => H z-(partialV D r z-1/2)) q = _
    rw [partialV_sub (hs.2.1 q hq) dH ((hrv.differentiableOn (by norm_num) q hq).sub_const (1/2))]
    congr 1
    simpa only [sub_eq_add_neg] using (partialV_add_const (F := partialV D r) (D := D) (p := q) (-(1/2):ℝ))
  have ew : EqOn (partialV D (partialU D r)) (fun q => (Λ/2)*(Ω q*r q)) D := by
    intro q hq
    rw [← partialU_partialV_comm (hr.of_le (by norm_num)) hs.2.1 hq (hcl q hq)]
    linear_combination (hs.2.2.2.2.2.2 q hq).2.1/2
  have eS := ribF2_quotient_second hs.2.1 hr hp hR
  have ePv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (eP.fderivWithin_eq_of_mem hp)
  have eQv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1)) (eQ.fderivWithin_eq_of_mem hp)
  change partialV D (partialV D (scalarP D r)) p = partialV D (fun q => partialV D H q+partialV D (partialU D r) q) p at ePv
  change partialV D (partialV D (scalarQ D r)) p = partialV D (fun q => partialV D H q-partialV D (partialV D r) q) p at eQv
  constructor
  · rw [ePv,partialV_add (hs.2.1 p hp) dhv druv,eS,partialV_congr ew hp]
    have eMul := GT03.partialV_const_mul (Λ/2) (hs.2.1 p hp)
      ((hs.2.2.1.differentiableOn (by norm_num) p hp).mul (hr.differentiableOn (by norm_num) p hp))
    have eProd := partialV_mul (hs.2.1 p hp) (hs.2.2.1.differentiableOn (by norm_num) p hp) (hr.differentiableOn (by norm_num) p hp)
    simp only [Pi.mul_def] at eMul eProd
    rw [eMul,eProd]
    dsimp only [S]
    ring
  · rw [eQv,partialV_sub (hs.2.1 p hp) dhv drvv,eS]

end CriticalCollapse.Ria279
