module

public import CriticalCollapse.Proofs.RiEps.BondiSharpMetricRows

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- RIE-BCU: the two outgoing null derivatives of the incoming gamma
jet follow from the sharp one-null Bondi estimates and the actual
chart. The weaker scalar supplier coefficient is absorbed first. -/
theorem gamma_mixedNull_from_scalarRows (B A T : ℝ)
    (hB : 0 ≤ B) (hAB : A ≤ B) (hT : 0 ≤ T) :
    ∃ J > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ},
      IsDoubleNullSolution 3 L D O r phi → IsCompact D →
      D ⊆ closure (interior D) →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) →
      ∀ p ∈ D, ∀ {U V X s : ℝ},
      0 < U → 0 < V → V ≤ U → 0 ≤ X → X = U/V →
      0 ≤ r p → r p ≤ U → |partialU D r p| ≤ 1 → partialV D r p ≤ 1 →
      (r p)^2*X^s ≤ T → r p*U*X^s ≤ T →
      let gamma := fun q => O q/partialV D r q
      |gamma p| ≤ B*X^s → |partialU D gamma p| ≤ B*X^s/U →
      |partialV D phi p| ≤ A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) →
      |partialU D (partialV D phi) p| ≤ A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/U →
      |partialV D (partialV D phi) p| ≤ A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V →
      |partialV D (partialV D (partialV D phi)) p| ≤
        A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2 →
      |partialV D (partialU D (partialV D phi)) p| ≤
        A*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/(U*V) →
      |partialV D (partialV D r) p| ≤ A/V →
      |partialV D (partialV D (partialV D r)) p| ≤ A/V^2 →
      |partialU D (partialV D r) p| ≤ B*r p*X^s →
      |partialV D (partialU D (partialV D r)) p| ≤ B*X^(s+1) →
      |partialV D (partialU D gamma) p| ≤ J*X^s/(U*V) ∧
      |partialV D (partialV D (partialU D gamma)) p| ≤ (1+A)*J*X^s/(U*V^2) := by
  obtain ⟨J,hJ,HJ⟩ := gammaOneN_from_primitiveRows B T hB hT
  refine ⟨J,hJ,?_⟩
  intro D O r phi L hs hc hcl hsections hP p hp U V X s hU hV hVU hX hXV
    hr0 hrU hQ hP1 hr2 hrUX gamma hg hgu ha hb hc2 hd he hh hj hk hell
  have hPpos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q := by linarith only [hP q hq]
  have hgReg : ContDiffOn ℝ 3 gamma D := hs.2.2.1.div
    (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1) (fun q hq => (hPpos q hq).ne')
  have Hone := HJ hs hc hcl hsections hP hp hU hV hVU hX hXV hr0 hrU hQ hr2 hrUX hg hgu
    (ha.trans (by gcongr)) (hb.trans (by gcongr)) (hc2.trans (by gcongr))
    (hd.trans (by gcongr)) (he.trans (by gcongr)) (hh.trans (by gcongr))
    (hj.trans (by gcongr)) hk hell
  have Hnull := (bondi_oneN_on_compactImage hs.2.1 hc hsections
    (hs.2.2.2.1.of_le (by norm_num)) hgReg hPpos).2 p hp
  have hvgu := Hone.2.1
  have hvvgu := Hone.2.2
  rw [Hnull.2.1] at hvgu
  rw [Hnull.2.2] at hvvgu
  exact bondi_inverseMixed_gamma (hPpos p hp) hP1 hU hV hh hvgu hvvgu

end CriticalCollapse.RiEps
