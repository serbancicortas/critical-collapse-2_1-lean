module

public import CriticalCollapse.Proofs.RiiEps.FirstStripCoveredReparam
public import CriticalCollapse.Proofs.NCData.DifferenceOperators
public import CriticalCollapse.Proofs.Gt36.BondiFields

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36

/-- RIIE1-BD (L.2567–2572). The multiplier in the source's difference
operator is the reciprocal Jacobian of the power reparametrization. -/
theorem first_chart_factor_inv_source {n : ℕ} (hn : 4 ≤ n) {eps V : ℝ}
    (hV : V < 0) :
    (firstChartFactor n eps V)⁻¹ = NCData.vEpsFactor n eps V := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : 0 ≤ |-(-V)^(2*(n : ℝ))| := abs_nonneg _
  have heq : (1-1/(2*(n : ℝ)))*eps*(eps-2) =
      -((1-1/(2*(n : ℝ)))*eps*(2-eps)) := by ring
  rw [first_chart_factor_formula hnR hV,NCData.vEpsFactor,B0.b0vOfV,abs_of_neg hV,heq]
  let b := |-(-V)^(2*(n : ℝ))|
  let p := (1-1/(2*(n : ℝ)))*eps*(2-eps)
  change (((n : ℝ)/NCData.nEps n eps)*b^p)⁻¹ = NCData.nEps n eps/n*b^(-p)
  rw [Real.rpow_neg hbase,mul_inv,inv_div]

/-- RIIE1-BD (L.2567–2572 and L.2616–2621). On a covered physical
first strip the gamma, gammabar and incoming scalar derivatives are
unchanged by the power reparametrization. The outgoing scalar row
used in the comparison is the source difference operator's exact
two-chart expression. The identities hold on both closed edges. -/
theorem first_strip_primary_reparam (n : ℕ) (hn : 4 ≤ n)
    {L uIn eps : ℝ} (hL : L < 0) (he : 0 < eps) (he16 : eps ≤ 1/16)
    (hu : uIn < sourceConeCutoff eps)
    {D DB : Set (ℝ × ℝ)} {O r phi phiB : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hcover : firstStripSourceDomain n L uIn eps ⊆ D) :
    let S := firstStripSourceDomain n L uIn eps
    let a := B0.b0Vchart n (vCurve ((1-eps)*Elem.b0c n) L uIn)
    let b := sourceStripEndpoint n L eps
    let I := Icc a b
    let w := firstChartCoordinate n eps
    let wi := Function.invFunOn w I
    let J := firstChartFactor n eps
    let P := (fun p : ℝ × ℝ => (p.1,w p.2)) '' S
    let Oe := fun p : ℝ × ℝ => O (p.1,wi p.2)/J (wi p.2)
    let re := fun p : ℝ × ℝ => r (p.1,wi p.2)
    let pe := fun p : ℝ × ℝ => phi (p.1,wi p.2)
    IsDoubleNullSolution 3 L P Oe re pe ∧
    ∀ p ∈ S, let q := (p.1,w p.2)
      bondiGamma P Oe re q = bondiGamma D O r p ∧
      bondiGammabar P re q = bondiGammabar D r p ∧
      partialU P pe q = partialU D phi p ∧
      partialV P pe q-(1-eps)*partialV DB phiB p =
        NCData.vEpsFactor n eps p.2*partialV D phi p-(1-eps)*partialV DB phiB p := by
  intro S a b I w wi J P Oe re pe
  have he1 : eps < 1 := he16.trans_lt (by norm_num)
  have hchart := first_strip_reparam_from_coverage n hn hL he he1 hu hsol hcover
  have hEnd := (source_strip_endpoint_bound n hn hL he he16).1
  refine ⟨hchart.1,?_⟩
  intro p hp q
  obtain ⟨hO,_,_,hRu,hRv,hFu,hFv⟩ := hchart.2 p hp
  change Oe q*J p.2 = O p at hO
  change partialU P re q = partialU D r p at hRu
  change partialV P re q = partialV D r p/J p.2 at hRv
  change partialU P pe q = partialU D phi p at hFu
  change partialV P pe q = partialV D phi p/J p.2 at hFv
  have hV : p.2 < 0 := hp.2.2.2.trans_lt hEnd
  refine ⟨?_,?_,hFu,?_⟩
  · rw [bondiGamma,bondiGamma,hRv,div_div_eq_mul_div,hO]
  · rw [bondiGammabar,bondiGammabar,hRu]
  · have hfactor : (J p.2)⁻¹ = NCData.vEpsFactor n eps p.2 :=
      first_chart_factor_inv_source hn hV
    rw [hFv,div_eq_mul_inv,hfactor,mul_comm (partialV D phi p)]

end CriticalCollapse.RiiEps
