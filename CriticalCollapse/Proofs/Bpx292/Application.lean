module

public import CriticalCollapse.Proofs.Bpx292.Reduction
public import CriticalCollapse.Proofs.SmallA150.B0E

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology Geom

/-- BP-RED(a), and L.330-331: agreement of the
radius on the vertex-removed triangle gives agreement of the classical
within-domain outgoing derivatives, including on its upper edge. -/
theorem bpRed_partialV {Λ rIn vStar : ℝ} {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev Ω2 r φ : ℝ × ℝ → ℝ}
    (hv : 0 < vStar) (hvr : vStar < 2 * rIn)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀ : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (lam : ℝ) (hD : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ)
    (hT : D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)})
    (hr : EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}))
    {p : ℝ × ℝ} (hp : p ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)}) :
    partialV D r p = partialV D₀ r0 p := by
  have hρ : 0 < vStar / 2 := by linarith
  have hρr : vStar / 2 ≤ rIn := by linarith
  have hdata : EqOn (phiLam φ₀ vStar lam) φ₀ (Icc 0 (vStar / 2)) := by
    intro x hx
    simp [phiLam, Chi.profile_eq_zero_of_le 5 hx.2]
  have hrest := GtCore148.gt19_restrict hD.1 hρ hρr hdata
  rw [hT] at hrest
  have hsub : domainOfDependence (vStar / 2) \ {(vStar, vStar)} ⊆ D := by
    intro q hq
    exact (hT.symm ▸ hq : q ∈ D ∩ domainOfDependence (vStar / 2)).1
  have hsub0 : domainOfDependence (vStar / 2) \ {(vStar, vStar)} ⊆ D₀ := by
    intro q hq
    rw [hD₀Dom]
    have hqv : q.2 ≤ vStar := by have := hq.1.2.2; linarith
    have hqu : q.1 < vStar := by
      by_contra hn
      exact hq.2 (Prod.ext (by linarith [hq.1.2.1]) (by linarith [hq.1.2.1]))
    exact ⟨⟨hq.1.1, hq.1.2.1, hqv.trans hvr.le⟩, hqu⟩
  have hQ := hrest.2.2.2.2.2.1.2.1
  have hd := hD.1.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num) p (hsub hp)
  have hd0 := hD₀.1.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num) p (hsub0 hp)
  calc
    partialV D r p = partialV (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) r p :=
      (Model2.partialV_subset hsub hQ hp hd).symm
    _ = partialV (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) r0 p :=
      Calc.partialV_congr hr hp
    _ = partialV D₀ r0 p := Model2.partialV_subset hsub0 hQ hp hd0

/-- Graph node BP-ROOT#apply-B0E: discharge
all five premises of the landed BP-B0E theorem. Every open BP predecessor is
an explicit source conclusion. The cone conclusion includes clauses (a)-(d)
and its limit, rather than only the limit consumed here. -/
theorem bpRoot_applyB0E_of_inputs {Λ rIn vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀ : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (B0_NOTRAP : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (lam : ℝ) (_hlam : 0 < lam) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ)
    (BP_RED :
    (D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} ∧
      EqOn Ω2 Ω0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn φ φ0Dev (domainOfDependence (vStar / 2) \ {(vStar, vStar)})) ∧
    ((vStar, vStar) ∉ D ∧
      D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} ∧
      centerEndpoint D = {(vStar, vStar)} ∧
      IsFirstSingularPoint rIn D (vStar, vStar) ∧ FormsSingularity rIn D) ∧
    (∀ p ∈ D, p.1 < vStar) ∧
    (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      Ω2 (u, vStar) = Ω0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      φ (u, vStar) = φ0Dev (u, vStar)))
    (BP_CONE :
      ((∀ u ∈ Ico 0 vStar, 0 < r (u, vStar) ∧ r (u, vStar) ≤ (vStar - u) / 2) ∧
        Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
      (∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) < 0 ∧ 0 < partialV D r (u, vStar)) ∧
      (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D Ω2 r (u, vStar)) ∧
      (∀ u ∈ Ico 0 vStar, hawkingMass Λ D Ω2 r (u, vStar) < 1 + (-Λ) * r (u, vStar)^2))
    (f : ℝ → ℝ) (uBar0 : ℝ) (vSharp : ℝ → ℝ)
    (BP_INST :
      (∃ uDprime ∈ Ioo uBar0 0, ∀ uBar ∈ Ico uDprime 0,
        ∃ q ∈ D, uBar ≤ f q.1 ∧ f q.1 < 0 ∧
          0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp uBar ∧ partialV D r q < 0) ∧
      (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0}) :
    centralSingularBoundary D = ∅ := by
  obtain ⟨⟨hT, -, hr, -⟩, ⟨-, -, hb, -, -⟩, hDu, hline⟩ := BP_RED
  apply SmallA150.bpB0e hm.1 hΛ hb hvStar.2 hDu
    (fun u hu => (hline u hu).1) BP_CONE.1.2
  · intro p hp hps htrap
    have hpE : p ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)} := by
      rw [← hT]
      exact ⟨hp, (hm.1.2.1 hp).1, (hm.1.2.1 hp).2.1, by linarith⟩
    have hbg : p ∈ D₀ := by
      rw [hD₀Dom]
      exact ⟨hm.1.2.1 hp, hDu p hp⟩
    have heq := bpRed_partialV hvStar.1 hvStar.2 hD₀Dom hD₀ lam hm hT hr hpE
    rw [heq] at htrap
    exact (B0_NOTRAP p hbg).not_gt htrap
  · exact BP_INST.2

end CriticalCollapse.Bpx292
