module

public import CriticalCollapse.Proofs.RrChainB.DeltaSystem
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull RiEps

/-- Graph node RR-F1-D (RR-F1-DOWNSTREAM §2.4): the complete gamma-form
delta system and the flagged coefficient split on a supplied common source
domain. The radius equation includes the regular centre. The formulas use
only gamma, radius and scalar jets; no tilde-lapse anomaly estimate is an
input. Nonzero outgoing radius jets are the source chart typing here. -/
theorem rrF1D_onSourceDomain {D : Set (ℝ × ℝ)}
    {O r phi OE rE phiE : ℝ × ℝ → ℝ} {phiΓ phiEΓ : ℝ → ℝ} {Λ eps : ℝ}
    (hs : IsDoubleNullSolution 3 Λ D O r phi)
    (he : IsDoubleNullSolution 3 Λ D OE rE phiE)
    (hB : HasCenterData D phiΓ O r phi) (hE : HasCenterData D phiEΓ OE rE phiE)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hP : partialV D r p ≠ 0) (hPE : partialV D rE p ≠ 0) :
    let g := fun q => O q/partialV D r q
    let ge := fun q => OE q/partialV D rE q
    let dp := scalarDifference phi phiE eps
    let dl := logarithmicGammaDifference g ge eps
    partialU D (partialV D (radiusDifference r rE)) p =
        (Λ/2)*g p*r p*partialV D r p*radiusDifferenceProduct D r rE g ge p ∧
    partialV D dl p =
        (rE p/partialV D rE p-r p/partialV D r p)*(partialV D phiE p)^2+
        (r p/partialV D r p)*partialV D dp p*
          (partialV D phiE p+partialV D (fun q => (1-eps)*phi q) p) ∧
    2*rE p*partialU D (partialV D dp) p+
        partialU D rE p*partialV D dp p+partialV D rE p*partialU D dp p =
        scalarDifferenceForcing D r rE phi eps p ∧
    partialV D (fun q => Real.log (OE q)) p =
        partialV D (fun q => Real.log (ge q)) p+
          partialV D (partialV D rE) p/partialV D rE p ∧
    partialV D (relativeGamma g ge) p =
        (1+relativeGamma g ge p)*(partialV D dl p-
          eps*(2-eps)*partialV D (fun q => Real.log (g q)) p) := by
  intro g ge dp dl
  have dg := Cont180.dwa_div (hs.2.2.1.differentiableOn (by norm_num) p hp)
    (differentiableWithinAt_partialV (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp) hP
  have de := Cont180.dwa_div (he.2.2.1.differentiableOn (by norm_num) p hp)
    (differentiableWithinAt_partialV (he.2.2.2.1.of_le (by norm_num)) hs.2.1 hp) hPE
  refine ⟨?_,rrF1D_logGamma hs he hp hP hPE,rrF1D_scalar hs he hp,
    rrF1D_coefficient he hp hPE,?_⟩
  · by_cases hr : r p = 0
    · have hrE : rE p = 0 := (hE.1 p hp).2.mpr ((hB.1 p hp).2.mp hr)
      have hmix : partialU D (partialV D (radiusDifference r rE)) p =
          partialU D (partialV D rE) p-partialU D (partialV D r) p := by
        have hfun : scalarDifference r rE 0 = radiusDifference r rE := by
          funext q
          simp [scalarDifference,radiusDifference]
        simpa only [hfun,sub_zero,one_mul] using
          scalarDifference_mixed hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
            (he.2.2.2.1.of_le (by norm_num)) (eps := 0) hp
      have hwr := (hs.2.2.2.2.2.2 p hp).2.1
      have hwre := (he.2.2.2.2.2.2 p hp).2.1
      rw [hmix,hr,mul_zero,zero_mul,zero_mul]
      rw [hr,mul_zero] at hwr
      rw [hrE,mul_zero] at hwre
      linarith only [hwr,hwre]
    · exact rrF1D_radius hs he hp hr hP hPE
  · exact rrF1D_relativeGamma (hs.2.1 p hp) dg de
      (div_ne_zero (hs.2.2.2.2.2.1 p hp).ne' hP)
      (div_ne_zero (he.2.2.2.2.2.1 p hp).ne' hPE)

end CriticalCollapse.RrChainB
