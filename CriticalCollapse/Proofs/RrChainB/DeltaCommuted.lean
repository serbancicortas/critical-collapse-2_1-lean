module

public import CriticalCollapse.Proofs.RrChainB.DeltaSystem
public import CriticalCollapse.Proofs.Rij276.SqrtCalculus

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2 (RR-63D-C2 §3.2, Lemma F): differentiating
the actual source forcing gives all five terms, with the exact coefficient
three on delta-r-v times phi-uv. All derivatives are within D. -/
theorem rr63Dc2_forcingDerivative {D : Set (ℝ × ℝ)}
    {r rE phi : ℝ × ℝ → ℝ} {eps : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D)
    (he : ContDiffOn ℝ 3 rE D) (hf : ContDiffOn ℝ 3 phi D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    let dr := radiusDifference r rE
    let fs := fun q => (1-eps)*phi q;
    -partialV D (scalarDifferenceForcing D r rE phi eps) p =
      3*partialV D dr p*partialU D (partialV D fs) p+
      2*dr p*partialU D (partialV D (partialV D fs)) p+
      partialU D (partialV D dr) p*partialV D fs p+
      partialU D dr p*partialV D (partialV D fs) p+
      partialV D (partialV D dr) p*partialU D fs p := by
  intro dr fs
  have hdr : ContDiffOn ℝ 3 dr D := he.sub hr
  have hfs : ContDiffOn ℝ 3 fs D := contDiffOn_const.mul hf
  have ddr := hdr.differentiableOn (by norm_num) p hp
  have ddu := differentiableWithinAt_partialU (hdr.of_le (by norm_num)) hD hp
  have ddv := differentiableWithinAt_partialV (hdr.of_le (by norm_num)) hD hp
  have dfsu := differentiableWithinAt_partialU (hfs.of_le (by norm_num)) hD hp
  have dfsv := differentiableWithinAt_partialV (hfs.of_le (by norm_num)) hD hp
  have fv2 : ContDiffOn ℝ 2 (partialV D fs) D := contDiffOn_partialV hfs hD
  have fuv1 : ContDiffOn ℝ 1 (partialU D (partialV D fs)) D := contDiffOn_partialU fv2 hD
  have dfsuv := fuv1.differentiableOn (by norm_num) p hp
  have hneg : partialV D (scalarDifferenceForcing D r rE phi eps) p =
      -partialV D (fun q => 2*dr q*partialU D (partialV D fs) q+
        partialU D dr q*partialV D fs q+partialV D dr q*partialU D fs q) p := by
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0,1))
      (fderivWithin_fun_neg (hD p hp))
  have h1 : DifferentiableWithinAt ℝ (fun q => 2*dr q*partialU D (partialV D fs) q) D p :=
    (ddr.const_mul 2).mul dfsuv
  have h2 : DifferentiableWithinAt ℝ (fun q => partialU D dr q*partialV D fs q) D p := ddu.mul dfsv
  have h3 : DifferentiableWithinAt ℝ (fun q => partialV D dr q*partialU D fs q) D p := ddv.mul dfsu
  rw [hneg,neg_neg,
    partialV_add (f := fun q => 2*dr q*partialU D (partialV D fs) q+partialU D dr q*partialV D fs q)
      (g := fun q => partialV D dr q*partialU D fs q) (hD p hp) (h1.add h2) h3,
    partialV_add (f := fun q => 2*dr q*partialU D (partialV D fs) q)
      (g := fun q => partialU D dr q*partialV D fs q) (hD p hp) h1 h2,
    partialV_mul (hD p hp) (ddr.const_mul 2) dfsuv,
    partialV_mul (hD p hp) ddu dfsv,partialV_mul (hD p hp) ddv dfsu,
    GT03.partialV_const_mul 2 (hD p hp) ddr,
    ← partialU_partialV_comm (hdr.of_le (by norm_num)) hD hp hpi,
    ← partialU_partialV_comm (hfs.of_le (by norm_num)) hD hp hpi,
    ← partialU_partialV_comm fv2 hD hp hpi]
  ring

/-- Graph node RR-63-DB (RR-63D-64C1 §1.4, equation W): the weighted
delta wave equation follows from the frozen field equations and contains
no derivative of the lapse. -/
theorem rr63Db_weightedWave {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {Λ eps : ℝ}
    (hs : IsDoubleNullSolution 3 Λ D O r phi)
    (he : IsDoubleNullSolution 3 Λ D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < rE p) :
    partialU D (partialV D (fun q => Real.sqrt (rE q)*scalarDifference phi phiE eps q)) p =
      scalarDifferenceForcing D r rE phi eps p/(2*Real.sqrt (rE p))+
      (Λ/4)*OE p*Real.sqrt (rE p)*scalarDifference phi phiE eps p-
      scalarDifference phi phiE eps p*partialU D rE p*partialV D rE p/
        (4*(Real.sqrt (rE p))^3) := by
  have hf : ContDiffOn ℝ 2 (scalarDifference phi phiE eps) D :=
    (he.2.2.2.2.1.of_le (by norm_num)).sub
      (contDiffOn_const.mul (hs.2.2.2.2.1.of_le (by norm_num)))
  rw [Rij276.sqrtProduct_mixed hs.2.1 (he.2.2.2.1.of_le (by norm_num)) hf hp hrp]
  have hw := rrF1D_scalar hs he (eps := eps) hp
  have hrw := (he.2.2.2.2.2.2 p hp).2.1
  have hsq := Real.sq_sqrt hrp.le
  have hn : Real.sqrt (rE p) ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  apply (mul_left_cancel₀ (show 2*Real.sqrt (rE p) ≠ 0 by positivity))
  field_simp
  rw [hsq]
  linear_combination 4*rE p*hw+2*rE p*scalarDifference phi phiE eps p*hrw

end CriticalCollapse.RrChainB
