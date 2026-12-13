module

public import CriticalCollapse.Proofs.RiiOwnerB.C0Source

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node P:main-proposition-region-ii#c0-estimates-II
(arXiv v1 L.1743–1747): all four comparisons and all six joint extensions
follow from the full C0B and C0X conclusions. The named C0X hypothesis
retains its positive limits and every closed-region comparison. -/
theorem c0EstimatesII_of_inputs (n : ℕ) (Λ C : ℝ) (hC : 0 < C) (c uIn : ℝ)
    (O R : ℝ × ℝ → ℝ) :
    let P := regionIIV n c Λ uIn
    (hRiiC0B : (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C * |p.1| ^ (2 : ℕ)) →
    (hRiiC0X : ∃ R_X G₀ V₀ W₀ M₀ : ℝ × ℝ → ℝ,
      ContinuousOn R_X (P ∪ coneC0Minus uIn) ∧ EqOn R_X R P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, |p.1| / 4 ≤ R_X p ∧ R_X p ≤ |p.1| ∧ 0 < R_X p) ∧
      ContinuousOn G₀ (P ∪ coneC0Minus uIn) ∧
      EqOn G₀ (fun p => O p / partialV P R p) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < G₀ p) ∧
      ContinuousOn V₀ (P ∪ coneC0Minus uIn) ∧ EqOn V₀ (partialV P R) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < V₀ p) ∧
      ContinuousOn W₀ (P ∪ coneC0Minus uIn) ∧ EqOn W₀ (fun p => Real.sqrt (O p)) P ∧
      (∀ p ∈ P ∪ coneC0Minus uIn, 0 < W₀ p) ∧
      ContinuousOn M₀ (P ∪ coneC0Minus uIn) ∧ EqOn M₀ (partialU P (partialV P R)) P ∧
      ∀ p ∈ P ∪ coneC0Minus uIn,
        (C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ G₀ p ∧
          G₀ p ≤ C * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ V₀ p ∧
          V₀ p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C⁻¹ * |p.1| ^ (c ^ 2) ≤ W₀ p ^ 2 ∧ W₀ p ^ 2 ≤ C * |p.1| ^ (c ^ 2))) →
        0 < C ∧ (∀ p ∈ P,
          (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1|) ∧
          (C⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
              O p / partialV P R p ∧
            O p / partialV P R p ≤ C *
              (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
          (C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
            partialV P R p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          (C⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C * |p.1| ^ (c ^ 2))) ∧
        ∃ rE uE gE vE oE mE : ℝ × ℝ → ℝ,
          ContinuousOn rE (P ∪ coneC0Minus uIn) ∧ EqOn rE R P ∧
          ContinuousOn uE (P ∪ coneC0Minus uIn) ∧ EqOn uE (partialU P R) P ∧
          ContinuousOn gE (P ∪ coneC0Minus uIn) ∧ EqOn gE (fun p => O p / partialV P R p) P ∧
          ContinuousOn vE (P ∪ coneC0Minus uIn) ∧ EqOn vE (partialV P R) P ∧
          ContinuousOn oE (P ∪ coneC0Minus uIn) ∧ EqOn oE (fun p => Real.sqrt (O p)) P ∧
          ContinuousOn mE (P ∪ coneC0Minus uIn) ∧ EqOn mE (partialU P (partialV P R)) P := by
  intro P hRiiC0B hRiiC0X
  obtain ⟨R₀, U₀, hR₀, eR₀, hU₀, eU₀, _⟩ := hRiiC0B.2
  obtain ⟨_, G₀, V₀, W₀, M₀, _, _, _, hG₀, eG₀, _, hV₀, eV₀, _, hW₀, eW₀, _, hM₀, eM₀, _⟩ := hRiiC0X
  refine ⟨hC, ?_, R₀, U₀, G₀, V₀, W₀, M₀, hR₀, eR₀, hU₀, eU₀, hG₀, eG₀,
    hV₀, eV₀, hW₀, eW₀, hM₀, eM₀⟩
  intro p hp
  have H := hRiiC0B.1 p hp
  exact ⟨⟨H.1.1, H.1.2.1⟩, H.2.1, H.2.2.1, H.2.2.2.1⟩

end CriticalCollapse.RiiOwnerB
