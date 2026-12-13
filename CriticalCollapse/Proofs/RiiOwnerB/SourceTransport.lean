module

public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalar

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph nodes P:main-proposition-region-ii#dV-phi-first-derivatives,
#lapse-first-derivative-u and #lapse-first-derivative-V
(arXiv v1 L.1755, L.1704, L.1712): all three literal integral formulas on the frozen
Region II chart, with both segments and all one-sided commutation inputs proved.
This is a source-domain analytic adapter. It leaves construction of the chart
solution and the quantitative/extension conclusions to the full graph roots. -/
theorem regionII_transport_formulas {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 Λ (regionIIV n c Λ uIn) Ω2 r φ)
    (hr : ∀ p ∈ regionIIV n c Λ uIn, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ regionIIV n c Λ uIn) :
    let R := regionIIV n c Λ uIn
    let a := uCurve c Λ (-|p.2| ^ (2 * n))
    let b := coordV n (vCurve c Λ p.1)
    let ℓ : ℝ × ℝ → ℝ := fun q => Real.log (Ω2 q)
    (Real.sqrt (r p) * partialV R φ p =
      Real.sqrt (r (a, p.2)) * partialV R φ (a, p.2) -
        ∫ t in a..p.1, (1 / (2 * Real.sqrt (r (t, p.2)))) *
          partialV R r (t, p.2) * partialU R φ (t, p.2)) ∧
    (partialU R ℓ p = partialU R ℓ (p.1, b) +
      ∫ W in b..p.2, (Λ / 2) * Ω2 (p.1, W) -
        partialU R φ (p.1, W) * partialV R φ (p.1, W)) ∧
    (partialV R ℓ p = partialV R ℓ (a, p.2) +
      ∫ t in a..p.1, (Λ / 2) * Ω2 (t, p.2) -
        partialU R φ (t, p.2) * partialV R φ (t, p.2)) := by
  intro R a b ℓ
  have hhor := regionIIV_horizontal hn hc hΛ (u := p.1) (V := p.2) hp
  have hver := regionIIV_vertical (by omega : 1 ≤ n) (u := p.1) (V := p.2) hp
  have hcl := (regionIIV_calculus hn hc hΛ (uIn := uIn)).2
  refine ⟨?_, ?_, ?_⟩
  · exact weightedWave_integral hsol hhor.1 hhor.2 (fun t ht => hr _ (hhor.2 t ht))
  · exact lapse_partialU_integral hsol hver.1 hver.2 (fun W hW => hcl (hver.2 W hW))
  · exact lapse_partialV_integral hsol hhor.1 hhor.2

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1796):
the literal differentiated integral formula on the frozen Region II chart.
The source segment and one-sided commutation hypotheses are discharged here;
the C³ chart solution and positive radius come from the earlier source chain. -/
theorem regionII_scalarSecond_integral {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn) Ω2 r φ)
    (hr : ∀ p ∈ regionIIV n c Λ uIn, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ regionIIV n c Λ uIn) :
    let R := regionIIV n c Λ uIn
    let a := uCurve c Λ (-|p.2| ^ (2 * n))
    partialV R (fun q => Real.sqrt (r q) * partialV R φ q) p =
      partialV R (fun q => Real.sqrt (r q) * partialV R φ q) (a, p.2) -
        ∫ t in a..p.1, partialV R
          (fun q => (1 / (2 * Real.sqrt (r q))) * partialV R r q * partialU R φ q) (t, p.2) := by
  intro R a
  have hhor := regionIIV_horizontal hn hc hΛ (u := p.1) (V := p.2) hp
  have hcl := (regionIIV_calculus hn hc hΛ (uIn := uIn)).2
  exact scalarSecond_integral hsol hr hhor.1 hhor.2 (fun t ht => hcl (hhor.2 t ht))

end CriticalCollapse.RiiOwnerB
