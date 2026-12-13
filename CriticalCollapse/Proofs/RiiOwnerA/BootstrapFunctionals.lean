module

public import CriticalCollapse.Proofs.RiiOwnerA.SourceIntegralContinuity
public import CriticalCollapse.Proofs.RiiOwnerA.GeometricContinuity
public import CriticalCollapse.Proofs.RiiOwnerA.ChartWaveSource
public import CriticalCollapse.Proofs.Rii283.BulkSourceGeometry
public import CriticalCollapse.Proofs.Riia291.Exponents

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull

/-- The four normalized Region II functionals of RII-MAIN-GAPS §6.2.
The scalar error uses the actual source chart Q and approximate scalar phiA;
the geometric derivatives use the actual solution carrier D. The 1/8
truncation is exactly the source truncation before the sublevel argument. -/
noncomputable def bootstrapQII (n : ℕ) (c Λ : ℝ) (D Q : Set (ℝ × ℝ))
    (Ω2 r φ φa : ℝ × ℝ → ℝ) : Fin 4 → (ℝ × ℝ) → ℝ :=
  let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
  ![fun p => |p.1| ^ (-Riia291.delta1 n) *
      ((∫ W in coordV n (vCurve c Λ p.1)..coordV n p.2, partialV Q ψ (p.1, W) ^ 2) +
        Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1|⁻¹ * partialV Q ψ q ^ 2)),
    fun p => |p.1| ^ (-Riia291.delta2 n) *
      (∫ t in p.1..uCurve c Λ (-|coordV n p.2| ^ (2 * n)), |t| ^ (c ^ 2) * partialU Q ψ (t, coordV n p.2) ^ 2),
    fun p => |p.1| ^ (-(2 - alphaC c) / 2) *
      (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℕ)) *
      |Ω2 p / max (partialV D r p) (1 / 8) - gammaA c Λ p|,
    fun p => |p.1| ^ (-(2 - alphaC c) / 2) *
      (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))⁻¹ * |partialV D r p - dvRA c Λ p|]

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2): all four actual normalized
bootstrap functionals are continuous on a source-past set. The source scalar
and approximate scalar supply their chart regularity internally; no integral
continuity hypothesis is imposed. -/
theorem bootstrapQII_continuous {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {D Q S : Set (ℝ × ℝ)} {Ω2 r φ φa : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hQ : UniqueDiffOn ℝ Q)
    (hmapD : MapsTo (Eiib299.chartW n) Q D)
    (hmapR : MapsTo (Eiib299.chartW n) Q (regionII c Λ uIn))
    (hneg : ∀ q ∈ Q, q.2 < 0)
    (hφa : ContDiffOn ℝ 2 φa (regionII c Λ uIn))
    (hSD : S ⊆ D) (hS : S ⊆ regionII c Λ uIn)
    (hSQ : MapsTo (fun p => (p.1, coordV n p.2)) S Q)
    (hpast : ∀ p ∈ S, Riixi300.regionIIBootXi c Λ uIn p.1 p.2 ⊆ S) :
    ∀ i, ContinuousOn (bootstrapQII n c Λ D Q Ω2 r φ φa i) S := by
  have hn1 : 1 ≤ n := by omega
  have hcB := Eiib299.csq_bounds_of_eq hn hc
  have hc0 : 0 < c ^ 2 := hcB.2.2.1
  have hcne : c ≠ 0 := by intro h; simp [h] at hc0
  have hR : UniqueDiffOn ℝ (regionII c Λ uIn) := Phias301.regionII_uniqueDiffOn hcne hΛ
  have hψ := (mixed_pullback_sub hQ hSol.2.1 hR hneg hmapD hmapR hSol.2.2.2.2.1 hφa).1
  let SV := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' S
  have hSV : SV ⊆ regionIIV n c Λ uIn := by
    rintro q ⟨p, hp, rfl⟩
    exact ⟨p, hS hp, rfl⟩
  have hSVQ : SV ⊆ Q := by rintro q ⟨p, hp, rfl⟩; exact hSQ hp
  have hpastV : ∀ p ∈ SV, regionIIRect n c Λ uIn p.1 p.2 ⊆ SV := by
    rintro q ⟨p, hp, rfl⟩ z hz
    have hpR := hS hp
    have hpuC : p.1 ≤ uCurve c Λ p.2 :=
      (Riixi300.xi_vCurve_le_iff_le_uCurve hcne hΛ hpR.2.1 hpR.2.2.2).1 hpR.2.2.1
    have hpB : p ∈ Riixi300.regionIIBootXi c Λ uIn p.1 p.2 := ⟨hpR, le_rfl, hpuC, le_rfl⟩
    have hzS := hpast p hp (Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hpR hpB hz)
    refine ⟨Eiib299.chartW n z, hzS, ?_⟩
    have hzneg : z.2 < 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn z).1 hz.1).2.2.2
    exact Prod.ext rfl (SmallB151.coordV_negPow hn1 hzneg.le)
  obtain ⟨hE1, hE2⟩ := energy_bootstrap_functionals_continuous hn hc hΛ hQ hSVQ hSV hpastV hψ
    (Riia291.delta1 n) (Riia291.delta2 n)
  have hcoord : Continuous (fun p : ℝ × ℝ => (p.1, coordV n p.2)) := by
    apply continuous_fst.prodMk
    unfold coordV
    exact ((continuous_abs.comp continuous_snd).rpow_const
      (fun _ => Or.inr (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ))))).neg
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, coordV n p.2)) S SV :=
    fun p hp => ⟨p, hp, rfl⟩
  obtain ⟨hG3, hG4⟩ := geometric_bootstrap_functionals_continuous hc0 hcB.2.1 hΛ hSol hSD hS
  intro i
  fin_cases i
  · exact hE1.comp hcoord.continuousOn hmaps
  · exact hE2.comp hcoord.continuousOn hmaps
  · exact hG3
  · exact hG4

end CriticalCollapse.RiiOwnerA
