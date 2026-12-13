module

public import CriticalCollapse.Proofs.Inv.INVp

/-!
# CTX-INV1: first-order outgoing traces

The carrier below is the order-one specialization of the source field class
`X^1_alpha (rho,t)` metric and
the within-triangle derivatives of `Inv.FieldClasses`.
-/

@[expose] public section

namespace CriticalCollapse
namespace Inv

open Set YClass

/-- Values of exactly order `k` coordinate partials on the field domain
. -/
def fieldOrderSet (k : ℕ) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Set ℝ :=
  {z | ∃ d : Fin k → Fin 2, ∃ p ∈ D, z = |fieldPartial k D f p d|}

/-- Supremum of the exact-order field partials in `fieldOrderSet`.
. -/
noncomputable def fieldOrderNorm (k : ℕ) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup (fieldOrderSet k D f)

/-- Exact-order field norms are nonnegative. -/
theorem fieldOrderNorm_nonneg (k : ℕ) (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    0 ≤ fieldOrderNorm k D f := by
  refine Real.sSup_nonneg ?_
  rintro z ⟨d, p, hp, rfl⟩
  exact abs_nonneg _

/-- The maximum `C¹` field norm is bounded by the source's sum of its order-zero
and order-one norms. -/
theorem fieldCkNorm_one_le_order_add (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (h0 : BddAbove (fieldOrderSet 0 D f)) (h1 : BddAbove (fieldOrderSet 1 D f)) :
    fieldCkNorm 1 D f ≤ fieldOrderNorm 0 D f + fieldOrderNorm 1 D f := by
  have hsup0 : ∀ z ∈ fieldOrderSet 0 D f, z ≤ fieldOrderNorm 0 D f :=
    fun z hz => le_csSup h0 hz
  have hsup1 : ∀ z ∈ fieldOrderSet 1 D f, z ≤ fieldOrderNorm 1 D f :=
    fun z hz => le_csSup h1 hz
  apply Real.sSup_le
  · rintro z ⟨n, hn, d, p, hp, rfl⟩
    interval_cases n
    · have hz : |fieldPartial 0 D f p d| ∈ fieldOrderSet 0 D f := ⟨d, p, hp, rfl⟩
      calc
        |fieldPartial 0 D f p d| ≤ fieldOrderNorm 0 D f := hsup0 _ hz
        _ ≤ fieldOrderNorm 0 D f + fieldOrderNorm 1 D f :=
          le_add_of_nonneg_right (fieldOrderNorm_nonneg 1 D f)
    · have hz : |fieldPartial 1 D f p d| ∈ fieldOrderSet 1 D f := ⟨d, p, hp, rfl⟩
      calc
        |fieldPartial 1 D f p d| ≤ fieldOrderNorm 1 D f := hsup1 _ hz
        _ ≤ fieldOrderNorm 0 D f + fieldOrderNorm 1 D f :=
          le_add_of_nonneg_left (fieldOrderNorm_nonneg 0 D f)
  · exact add_nonneg (fieldOrderNorm_nonneg 0 D f) (fieldOrderNorm_nonneg 1 D f)

/-- The source `X^1_alpha` class on `Delta(t₀,t₀+δ)`:
`C¹` regularity and finite order-one Euclidean Holder and vertex-weighted
quotients, with exponent `alpha - 1/2` and `alpha`. -/
def MemX1Alpha (α t₀ δ : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  let D := triangle t₀ δ
  1 / 2 < α ∧ α < 1 ∧ 0 < δ ∧ ContDiffOn ℝ 1 f D ∧
    BddAbove (fieldCkSet 1 D f) ∧
    BddAbove (fieldHolderSet 1 (α - 1 / 2) D f) ∧
    BddAbove (fieldWeightedSet 1 α D f)

/-- The order-one source size used for the trace estimate
. -/
noncomputable def x1AlphaNorm (α t₀ δ : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  fieldOrderNorm 0 (triangle t₀ δ) f + fieldOrderNorm 1 (triangle t₀ δ) f +
    fieldCombinedSemi 1 (α - 1 / 2) α (triangle t₀ δ) f

/-- Graph node CTX-INV1: the translated level-one
outgoing trace of an `X^1_alpha` field lies in `Y^1_alpha`, with the uniform
source bound `C¹ + 1.81 <psi>₁ ≤ 2 ||psi||_{X¹}`. -/
theorem ctxInv1_trace {α t₀ δ : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hψ : MemX1Alpha α t₀ δ ψ) :
    ∀ u₁ ∈ Ico t₀ (t₀ + δ),
      MemY1 α (t₀ + δ - u₁) (outgoingTraceData ψ u₁) ∧
        y1Norm α (t₀ + δ - u₁) (outgoingTraceData ψ u₁) ≤
          fieldOrderNorm 0 (triangle t₀ δ) ψ + fieldOrderNorm 1 (triangle t₀ δ) ψ +
            (181 / 100) * fieldCombinedSemi 1 (α - 1 / 2) α (triangle t₀ δ) ψ ∧
        fieldOrderNorm 0 (triangle t₀ δ) ψ + fieldOrderNorm 1 (triangle t₀ δ) ψ +
            (181 / 100) * fieldCombinedSemi 1 (α - 1 / 2) α (triangle t₀ δ) ψ ≤
          2 * x1AlphaNorm α t₀ δ ψ := by
  intro u₁ hu
  obtain ⟨hα, _hαlt, hδ, hC1, hCk, hHb, hWb⟩ := hψ
  obtain ⟨hck, hbdd, hw⟩ := trace_bounds (n := 1) hα hδ hC1 hCk hHb hWb hu.1 hu.2
  have hcd := outgoingTraceData_contDiffOn hC1 hu.1 hu.2
  have h0 : BddAbove (fieldOrderSet 0 (triangle t₀ δ) ψ) := hCk.mono (by
    rintro z ⟨d, p, hp, rfl⟩
    exact ⟨0, by omega, d, p, hp, rfl⟩)
  have h1 : BddAbove (fieldOrderSet 1 (triangle t₀ δ) ψ) := hCk.mono (by
    rintro z ⟨d, p, hp, rfl⟩
    exact ⟨1, le_rfl, d, p, hp, rfl⟩)
  have hck' : ckNorm 1 (t₀ + δ - u₁) (outgoingTraceData ψ u₁) ≤
      fieldOrderNorm 0 (triangle t₀ δ) ψ + fieldOrderNorm 1 (triangle t₀ δ) ψ :=
    hck.trans (fieldCkNorm_one_le_order_add _ _ h0 h1)
  refine ⟨⟨hcd, hbdd⟩, ?_⟩
  constructor
  · unfold y1Norm y1Semi
    exact add_le_add hck' hw
  · unfold x1AlphaNorm
    have hSnonneg := fieldCombinedSemi_nonneg 1 (α - 1 / 2) α (triangle t₀ δ) ψ
    have h0nonneg := fieldOrderNorm_nonneg 0 (triangle t₀ δ) ψ
    have h1nonneg := fieldOrderNorm_nonneg 1 (triangle t₀ δ) ψ
    nlinarith [hSnonneg, h0nonneg, h1nonneg]

end Inv
end CriticalCollapse
