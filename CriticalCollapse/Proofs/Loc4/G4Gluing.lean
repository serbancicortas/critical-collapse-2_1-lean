module

public import Mathlib

/-!
# C3-UPG#restart-G4-gluing

One-dimensional gluing of the `β`-Hölder bound of `G⁗ = 2 ∂_v⁴ r(u₁, ·)` across the overlap
`[τ_k − η/2, τ_k]` of the two pieces `[u₁, τ_k]` and `[τ_k − η/2, w]` of `S_k = [u₁, w]`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Loc4

open Set

/-- Graph node C3-UPG#restart-G4-gluing: let `g = ∂_v⁴ r(u₁,·)` and
`G⁗ = 2 g`. If `G⁗` has `β`-Hölder bound `H₁` on `[u₁, τ]` and `H₂` on `[τ − η/2, w]`
(the pieces overlap in `[τ − η/2, τ]`, of length `η/2`), and `|g| ≤ K` on `S = [u₁, w]`, then
for all `v, v' ∈ S`,
`|G⁗ v − G⁗ v'| ≤ (2 max(H₁, H₂) + 4 (2/η)^β K) |v − v'|^β`, i.e.
`[G⁗]_{β,S} ≤ 2 max(pieces) + 4 (2/η)^β sup |∂⁴ r|`. -/
theorem c3Upg_restartG4Gluing (g : ℝ → ℝ) (u₁ τ w η β H₁ H₂ K : ℝ)
    (hη : 0 < η) (hβ : 0 ≤ β) (hu : u₁ ≤ τ - η / 2) (hw : τ ≤ w)
    (h₁ : ∀ x ∈ Icc u₁ τ, ∀ y ∈ Icc u₁ τ,
      |2 * g x - 2 * g y| ≤ H₁ * |x - y| ^ β)
    (h₂ : ∀ x ∈ Icc (τ - η / 2) w, ∀ y ∈ Icc (τ - η / 2) w,
      |2 * g x - 2 * g y| ≤ H₂ * |x - y| ^ β)
    (hK : ∀ x ∈ Icc u₁ w, |g x| ≤ K) :
    ∀ v ∈ Icc u₁ w, ∀ v' ∈ Icc u₁ w,
      |2 * g v - 2 * g v'| ≤
        (2 * max H₁ H₂ + 4 * (2 / η) ^ β * K) * |v - v'| ^ β := by
  -- the overlap is nondegenerate, so `H₁, H₂ ≥ 0`
  have hpos : (0 : ℝ) < (η / 2) ^ β := Real.rpow_pos_of_pos (by linarith) _
  have hdist : |(τ - η / 2) - τ| = η / 2 := by
    rw [abs_sub_comm]; rw [abs_of_pos (by linarith)]; ring
  have hH₁ : 0 ≤ H₁ := by
    have := h₁ (τ - η / 2) ⟨hu, by linarith⟩ τ ⟨by linarith, le_rfl⟩
    rw [hdist] at this
    by_contra hc
    push Not at hc
    have : H₁ * (η / 2) ^ β < 0 := mul_neg_of_neg_of_pos hc hpos
    linarith [abs_nonneg (2 * g (τ - η / 2) - 2 * g τ)]
  have hH₂ : 0 ≤ H₂ := by
    have := h₂ (τ - η / 2) ⟨le_rfl, by linarith⟩ τ ⟨by linarith, hw⟩
    rw [hdist] at this
    by_contra hc
    push Not at hc
    have : H₂ * (η / 2) ^ β < 0 := mul_neg_of_neg_of_pos hc hpos
    linarith [abs_nonneg (2 * g (τ - η / 2) - 2 * g τ)]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK u₁ ⟨le_rfl, by linarith⟩)
  have hc0 : 0 ≤ (2 / η) ^ β := Real.rpow_nonneg (by positivity) _
  intro v hv v' hv'
  have hd0 : 0 ≤ |v - v'| ^ β := Real.rpow_nonneg (abs_nonneg _) _
  have hextra : 0 ≤ 4 * (2 / η) ^ β * K * |v - v'| ^ β := by positivity
  have hmax : max H₁ H₂ ≤ 2 * max H₁ H₂ := by
    have : 0 ≤ max H₁ H₂ := le_max_of_le_left hH₁
    linarith
  rw [add_mul]
  -- case analysis on the pieces
  by_cases c₁ : v ∈ Icc u₁ τ ∧ v' ∈ Icc u₁ τ
  · have := h₁ v c₁.1 v' c₁.2
    have : H₁ * |v - v'| ^ β ≤ 2 * max H₁ H₂ * |v - v'| ^ β :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hmax) hd0
    linarith
  by_cases c₂ : v ∈ Icc (τ - η / 2) w ∧ v' ∈ Icc (τ - η / 2) w
  · have := h₂ v c₂.1 v' c₂.2
    have : H₂ * |v - v'| ^ β ≤ 2 * max H₁ H₂ * |v - v'| ^ β :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hmax) hd0
    linarith
  -- different pieces: the distance exceeds `η/2`
  have hfar : η / 2 < |v - v'| := by
    by_contra hc
    rw [not_lt, abs_le] at hc
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨hv1', hv2'⟩ := hv'
    rcases le_or_gt v τ with a | a <;> rcases le_or_gt v' τ with b | b
    · exact c₁ ⟨⟨hv1, a⟩, ⟨hv1', b⟩⟩
    · exact c₂ ⟨⟨by linarith, hv2⟩, ⟨by linarith, hv2'⟩⟩
    · exact c₂ ⟨⟨by linarith, hv2⟩, ⟨by linarith, hv2'⟩⟩
    · exact c₂ ⟨⟨by linarith, hv2⟩, ⟨by linarith, hv2'⟩⟩
  have hone : 1 ≤ (2 / η) ^ β * |v - v'| ^ β := by
    rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]
    apply Real.one_le_rpow _ hβ
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    linarith
  have hsup : |2 * g v - 2 * g v'| ≤ 4 * K := by
    have a := hK v hv
    have b := hK v' hv'
    calc |2 * g v - 2 * g v'| ≤ |2 * g v| + |2 * g v'| := abs_sub _ _
      _ = 2 * |g v| + 2 * |g v'| := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ 4 * K := by linarith
  have : 4 * K ≤ 4 * (2 / η) ^ β * K * |v - v'| ^ β := by
    have := mul_le_mul_of_nonneg_left hone (by positivity : (0 : ℝ) ≤ 4 * K)
    nlinarith
  have : 0 ≤ 2 * max H₁ H₂ * |v - v'| ^ β :=
    mul_nonneg (by linarith [le_max_of_le_left (c := H₂) hH₁]) hd0
  linarith

end Loc4
end CriticalCollapse
