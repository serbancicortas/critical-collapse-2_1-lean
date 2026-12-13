module

public import CriticalCollapse.Proofs.RrChainB.WeightedDeltaBounds

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set Filter Topology DoubleNull RiEps

/-- Graph node RR-63-DC2, commuted W (RR-63D-C2 §3.3): the exact
four-term equation for the actual weighted scalar difference. Only local
positive-radius regularity is used; sqrt(r) is never assumed C3 at the
centre. The potential is the source expression, with Omega² understood
as gamma times the outgoing radius derivative. -/
theorem rr63Dc2_weightedCommuted {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {Lambda eps : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (he : IsDoubleNullSolution 3 Lambda D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) (hrp : 0 < rE p) :
    let f := scalarDifference phi phiE eps
    let w := fun q => Real.sqrt (rE q)*f q
    let F := scalarDifferenceForcing D r rE phi eps
    let V := fun q => (Lambda/4)*OE q-
      partialU D rE q*partialV D rE q/(4*(rE q)^2)
    partialU D (partialV D (partialV D w)) p =
      partialV D F p/(2*Real.sqrt (rE p))-
      F p*partialV D rE p/(4*(Real.sqrt (rE p))^3)+
      partialV D V p*w p+V p*partialV D w p := by
  intro f w F V
  have hD := hs.2.1
  have hr3 : ContDiffOn ℝ 3 rE D := he.2.2.2.1.of_le (by norm_num)
  have hf3 : ContDiffOn ℝ 3 f D := he.2.2.2.2.1.sub (contDiffOn_const.mul hs.2.2.2.2.1)
  have hdr3 : ContDiffOn ℝ 3 (radiusDifference r rE) D :=
    hr3.sub (hs.2.2.2.1.of_le (by norm_num))
  have hfs3 : ContDiffOn ℝ 3 (fun q => (1-eps)*phi q) D :=
    contDiffOn_const.mul hs.2.2.2.2.1
  have hdrU : ContDiffOn ℝ 2 (partialU D (radiusDifference r rE)) D := contDiffOn_partialU hdr3 hD
  have hdrV : ContDiffOn ℝ 2 (partialV D (radiusDifference r rE)) D := contDiffOn_partialV hdr3 hD
  have hfsU : ContDiffOn ℝ 2 (partialU D (fun q => (1-eps)*phi q)) D := contDiffOn_partialU hfs3 hD
  have hfsV : ContDiffOn ℝ 2 (partialV D (fun q => (1-eps)*phi q)) D := contDiffOn_partialV hfs3 hD
  have hfsUV : ContDiffOn ℝ 1 (partialU D (partialV D (fun q => (1-eps)*phi q))) D :=
    contDiffOn_partialU hfsV hD
  have hF1 : ContDiffOn ℝ 1 F D :=
    ((((contDiffOn_const.mul (hdr3.of_le (by norm_num))).mul hfsUV).add
      ((hdrU.of_le (by norm_num)).mul (hfsV.of_le (by norm_num)))).add
      ((hdrV.of_le (by norm_num)).mul (hfsU.of_le (by norm_num)))).neg
  have dr := hr3.differentiableOn (by norm_num) p hp
  have dS := dr.sqrt hrp.ne'
  have dF := hF1.differentiableOn one_ne_zero p hp
  have dU := differentiableWithinAt_partialU (hr3.of_le (by norm_num)) hD hp
  have dV := differentiableWithinAt_partialV (hr3.of_le (by norm_num)) hD hp
  have dO := he.2.2.1.differentiableOn (by norm_num) p hp
  have dPot : DifferentiableWithinAt ℝ V D p :=
    (dO.const_mul _).sub (Cont180.dwa_div (dU.mul dV) ((dr.pow 2).const_mul 4) (by positivity))
  have hw3 : ContDiffWithinAt ℝ 3 w D p := ((hr3 p hp).sqrt hrp.ne').mul (hf3 p hp)
  have dw := hw3.differentiableWithinAt (by norm_num)
  have hwV : ContDiffWithinAt ℝ 2 (partialV D w) D p :=
    hw3.fderivWithin_right_apply (k := fun _ => ((0:ℝ),1))
      (m := 2) contDiffWithinAt_const hD (by norm_num) hp
  have hc := Rij276.partialUV_comm_withinAt hD hp hwV hpi
  have hEq : (partialU D (partialV D w)) =ᶠ[𝓝[D] p]
      (fun q => F q/(2*Real.sqrt (rE q))+V q*w q) := by
    filter_upwards [self_mem_nhdsWithin,(hr3.continuousOn p hp).eventually_const_lt hrp] with q hq hpos
    have HW := rr63Db_weightedWave hs he (eps := eps) hq hpos
    change partialU D (partialV D w) q = _ at HW
    rw [HW]
    dsimp only [V,w,F,f]
    have hsq := Real.sq_sqrt hpos.le
    have hne : Real.sqrt (rE q) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hpow : (rE q)^2 = (Real.sqrt (rE q))^4 := by
      calc
        _ = ((Real.sqrt (rE q))^2)^2 := congrArg (fun z : ℝ => z^2) hsq.symm
        _ = _ := by ring
    rw [hpow]
    field_simp
    ring
  have hDiff := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
    (hEq.fderivWithin_eq_of_mem hp)
  change partialV D (partialU D (partialV D w)) p =
    partialV D (fun q => F q/(2*Real.sqrt (rE q))+V q*w q) p at hDiff
  have hne : Real.sqrt (rE p) ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have hQuot : partialV D (fun q => F q/(2*Real.sqrt (rE q))) p =
      partialV D F p/(2*Real.sqrt (rE p))-F p*partialV D rE p/(4*(Real.sqrt (rE p))^3) := by
    rw [Cont180.partialV_div' (hD p hp) (by positivity) dF (dS.const_mul 2),
      GT03.partialV_const_mul 2 (hD p hp) dS,Rij276.partialV_sqrt (hD p hp) dr hrp.ne']
    field_simp
    ring
  rw [← hc] at hDiff
  rw [hDiff,partialV_add (f := fun q => F q/(2*Real.sqrt (rE q)))
      (g := fun q => V q*w q) (hD p hp)
      (Cont180.dwa_div dF (dS.const_mul 2) (by positivity)) (dPot.mul dw),
    hQuot,partialV_mul (hD p hp) dPot dw]
  ring

/-- Graph node RR-63-DC2, derivative of the source potential
(RR-63D-C2 §3.3): its four contributions are the differentiated metric
factor, mixed radius jet, second outgoing radius jet, and cubic radius
denominator. This is the complete within-domain expansion. -/
theorem rr63Dc2_potentialDerivative {D : Set (ℝ × ℝ)}
    {O r : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hO : DifferentiableWithinAt ℝ O D p) (hrp : r p ≠ 0) :
    partialV D (fun q => (Lambda/4)*O q-
      partialU D r q*partialV D r q/(4*(r q)^2)) p =
      (Lambda/4)*partialV D O p-
      (partialU D (partialV D r) p*partialV D r p+
        partialU D r p*partialV D (partialV D r) p)/(4*(r p)^2)+
      partialU D r p*(partialV D r p)^2/(2*(r p)^3) := by
  have dr := hr.differentiableOn (by norm_num) p hp
  have dU := differentiableWithinAt_partialU hr hD hp
  have dV := differentiableWithinAt_partialV hr hD hp
  have hn : 4*(r p)^2 ≠ 0 := by positivity
  rw [partialV_sub (f := fun q => (Lambda/4)*O q)
      (g := fun q => partialU D r q*partialV D r q/(4*(r q)^2))
      (hD p hp) (hO.const_mul _) (Cont180.dwa_div (dU.mul dV) ((dr.pow 2).const_mul 4) hn),
    GT03.partialV_const_mul _ (hD p hp) hO,
    Cont180.partialV_div' (f := fun q => partialU D r q*partialV D r q)
      (g := fun q => 4*(r q)^2) (hD p hp) hn (dU.mul dV) ((dr.pow 2).const_mul 4),
    partialV_mul (hD p hp) dU dV,
    GT03.partialV_const_mul (g := fun q => (r q)^2) 4 (hD p hp) (dr.pow 2),
    partialV_sq (hD p hp) dr,
    ← partialU_partialV_comm hr hD hp hpi]
  field_simp
  ring

end CriticalCollapse.RrChainB
