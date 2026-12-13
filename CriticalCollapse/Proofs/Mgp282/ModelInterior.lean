module

public import CriticalCollapse.Proofs.Mgp282.SmoothFlow
public import CriticalCollapse.Proofs.Mgp282.ChartInterior

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–633): the actual
model straightening diffeomorphism restricts to a C² diffeomorphism
between the ambient interiors of the two source domains. -/
lemma straightening_interior {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let V := timeLabelMap D r '' (P \ centerLine)
    let U := bondiImage D r (P \ centerLine)
    let χ := flowMap (straighteningRadius D P r)
    let ψ := straighteningInverse D P r
    BijOn χ (interior V) (interior U) ∧ MapsTo ψ (interior U) (interior V) ∧
      LeftInvOn ψ χ (interior V) ∧ RightInvOn ψ χ (interior U) ∧
      ContDiffOn ℝ 2 χ (interior V) ∧ ContDiffOn ℝ 2 ψ (interior U) := by
  dsimp only
  let V := timeLabelMap D r '' (P \ centerLine)
  let U := bondiImage D r (P \ centerLine)
  let χ := flowMap (straighteningRadius D P r)
  let ψ := straighteningInverse D P r
  obtain ⟨hb,hl,hr,hc,hci⟩ := straightening_regular hΛ h hP hpast hv
  change BijOn χ V U at hb
  change LeftInvOn ψ χ V at hl
  change RightInvOn ψ χ U at hr
  change ContDiffOn ℝ 2 χ V at hc
  change ContDiffOn ℝ 2 ψ U at hci
  have hmψ : MapsTo ψ U V := by
    intro q hq
    obtain ⟨p,hp,he⟩ := hb.surjOn hq
    rw [← he,hl hp]
    exact hp
  have huV := timeLabel_uniqueDiffOn hΛ h hP hpast hv hSU
  have huU := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  have hmχi := chart_maps_interior huV (hc.of_le (by norm_num)) (hci.of_le (by norm_num)) hb.mapsTo hl
  have hmψi := chart_maps_interior huU (hci.of_le (by norm_num)) (hc.of_le (by norm_num)) hmψ hr
  refine ⟨⟨hmχi,hb.injOn.mono interior_subset,?_⟩,hmψi,hl.mono interior_subset,
    hr.mono interior_subset,hc.mono interior_subset,hci.mono interior_subset⟩
  intro q hq
  exact ⟨ψ q,hmψi hq,hr (interior_subset hq)⟩

end CriticalCollapse.Mgp282
