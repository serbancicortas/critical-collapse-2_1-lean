module

public import CriticalCollapse.Proofs.Bpx292.Glue

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set

/-- Graph node BP-GAUGE, exterior-domain calculus input
: restricting a classical development to the
closed exterior half-strip preserves the source solution and its within
partials, including on the incoming cone. -/
theorem bpGauge_exterior {Λ R vStar : ℝ} (hvr : vStar < 2 * R)
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 3 Λ R φd D Ω2 r φ) :
    UniqueDiffOn ℝ (D ∩ {p | vStar ≤ p.2}) ∧
    IsDoubleNullSolution 3 Λ (D ∩ {p | vStar ≤ p.2}) Ω2 r φ ∧
    (∀ p ∈ D ∩ {p | vStar ≤ p.2},
      partialU (D ∩ {p | vStar ≤ p.2}) r p = partialU D r p ∧
      partialV (D ∩ {p | vStar ≤ p.2}) r p = partialV D r p ∧
      hawkingMass Λ (D ∩ {p | vStar ≤ p.2}) Ω2 r p = hawkingMass Λ D Ω2 r p) := by
  let K : Set (ℝ × ℝ) := domainOfDependence R ∩ {p | vStar ≤ p.2}
  have hconv : Convex ℝ K :=
    (CentreExt.convex_centreTriangle 0 (2 * R)).inter
      (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ vStar)
  have hinterior : (interior K).Nonempty := by
    let O : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 2 * R ∧ vStar < p.2}
    have hO : IsOpen O :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          ((isOpen_lt continuous_snd continuous_const).inter
            (isOpen_lt continuous_const continuous_snd)))
    have hsub : O ⊆ K := by
      intro p hp
      exact ⟨⟨hp.1.le, hp.2.1.le, hp.2.2.1.le⟩, hp.2.2.2.le⟩
    let z : ℝ := max 0 vStar
    have hz : z < 2 * R := max_lt (by linarith [hd.1]) hvr
    refine ⟨((2 * R - z) / 4, (z + 2 * R) / 2), interior_maximal hsub hO ?_⟩
    have hz0 : 0 ≤ z := le_max_left _ _
    have hzv : vStar ≤ z := le_max_right _ _
    dsimp only [O, mem_setOf_eq]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨U, hU, hDU⟩ := hd.2.2.1
  have hE : D ∩ {p | vStar ≤ p.2} = K ∩ U := by
    rw [hDU]
    ext p
    simp only [K, mem_inter_iff, mem_setOf_eq]
    tauto
  have huniq : UniqueDiffOn ℝ (D ∩ {p | vStar ≤ p.2}) := by
    rw [hE]
    exact (uniqueDiffOn_convex hconv hinterior).inter hU
  have hsub : D ∩ {p | vStar ≤ p.2} ⊆ D := inter_subset_left
  refine ⟨huniq, Model2.isDoubleNullSolution_mono hd.2.2.2.2.2.1 hsub huniq, ?_⟩
  intro p hp
  have hdiff := hd.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num) p hp.1
  have hu := Model2.partialU_subset hsub huniq hp hdiff
  have hv := Model2.partialV_subset hsub huniq hp hdiff
  exact ⟨hu, hv, by simp only [hawkingMass, hu, hv]⟩

end CriticalCollapse.Bpx292
