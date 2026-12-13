module

public import CriticalCollapse.Proofs.RrChainB.DeltaCommuted

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-63-DC2, D3uvv (RR-63D-C2 §3.7): differentiating
the actual delta scalar equation gives its complete commuted equation.
The coefficient three follows from both mixed-derivative commutations;
all endpoint derivatives remain within the source domain. -/
theorem rr63Dc2_scalarCommuted {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {Lambda eps : ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (he : IsDoubleNullSolution 3 Lambda D OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    let f := scalarDifference phi phiE eps
    2*rE p*partialU D (partialV D (partialV D f)) p =
      partialV D (scalarDifferenceForcing D r rE phi eps) p-
      3*partialV D rE p*partialU D (partialV D f) p-
      partialU D (partialV D rE) p*partialV D f p-
      partialU D rE p*partialV D (partialV D f) p-
      partialV D (partialV D rE) p*partialU D f p := by
  intro f
  have hD := hs.2.1
  have hr : ContDiffOn ℝ 3 rE D := he.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 3 f D := he.2.2.2.2.1.sub (contDiffOn_const.mul hs.2.2.2.2.1)
  have hfV : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV hf hD
  have hfUV : ContDiffOn ℝ 1 (partialU D (partialV D f)) D := contDiffOn_partialU hfV hD
  have dr := hr.differentiableOn (by norm_num) p hp
  have dru := differentiableWithinAt_partialU (hr.of_le (by norm_num)) hD hp
  have drv := differentiableWithinAt_partialV (hr.of_le (by norm_num)) hD hp
  have dfu := differentiableWithinAt_partialU (hf.of_le (by norm_num)) hD hp
  have dfv := hfV.differentiableOn (by norm_num) p hp
  have dfuv := hfUV.differentiableOn (by norm_num) p hp
  have hEq : EqOn
      (fun q => 2*rE q*partialU D (partialV D f) q+
        partialU D rE q*partialV D f q+partialV D rE q*partialU D f q)
      (scalarDifferenceForcing D r rE phi eps) D :=
    fun q hq => rrF1D_scalar hs he hq
  have H := partialV_congr hEq hp
  rw [partialV_add
      (f := fun q => 2*rE q*partialU D (partialV D f) q+partialU D rE q*partialV D f q)
      (g := fun q => partialV D rE q*partialU D f q)
      (hD p hp) (((dr.const_mul 2).mul dfuv).add (dru.mul dfv)) (drv.mul dfu),
    partialV_add (f := fun q => 2*rE q*partialU D (partialV D f) q)
      (g := fun q => partialU D rE q*partialV D f q)
      (hD p hp) ((dr.const_mul 2).mul dfuv) (dru.mul dfv),
    partialV_mul (hD p hp) (dr.const_mul 2) dfuv,
    partialV_mul (hD p hp) dru dfv,partialV_mul (hD p hp) drv dfu,
    GT03.partialV_const_mul 2 (hD p hp) dr,
    ← partialU_partialV_comm (hr.of_le (by norm_num)) hD hp hpi,
    ← partialU_partialV_comm (hf.of_le (by norm_num)) hD hp hpi,
    ← partialU_partialV_comm hfV hD hp hpi] at H
  linarith only [H]

end CriticalCollapse.RrChainB
