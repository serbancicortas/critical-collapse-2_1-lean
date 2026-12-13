module

public import CriticalCollapse.Proofs.Loc4Thm171.Liminf

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Loc4D3
open _root_.CriticalCollapse.Inv Flat

/-- Graph node LOC4-THM#limit-regularity: all source
clauses, including the liminf sandwich, stated directly. The hypotheses permit
any sequence in the source high-order ball with the stated low-order limit,
so in particular the iterates furnished by LOC4-THM#contraction. -/
theorem loc4Thm_limitRegularity {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hδm : δ ≤ deltaM delta14 Λ κ m) {Xs : ℕ → Triple} {X : Triple}
    (hXs : ∀ n, Xs n ∈ highOrderBall Λ t₀ δ κ F (m + 1))
    (hlow : TripleJetLimit (deltaJ t₀ δ) Xs X) :
    ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ) ∧
    (∀ j, 3 ≤ j → j ≤ m →
      topTripleNorm j (deltaJ t₀ δ) X ≤ liminf (fun n => topTripleNorm j (deltaJ t₀ δ) (Xs n)) atTop ∧
      liminf (fun n => topTripleNorm j (deltaJ t₀ δ) (Xs n)) atTop ≤ MSeq Λ κ j) ∧
    fieldCkNorm (m + 1) (deltaJ t₀ δ) X.1 + fieldCkNorm m (deltaJ t₀ δ) X.2.1 +
      fieldCkNorm m (deltaJ t₀ δ) X.2.2 ≤ 3 * LSeq Λ κ m ∧
    (∀ d : Fin (m + 1) → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
      |fieldPartial (m + 1) (deltaJ t₀ δ) X.1 x d - fieldPartial (m + 1) (deltaJ t₀ δ) X.1 y d| ≤
        Real.sqrt 2 * MSeq Λ κ (m + 1) * ZClass.zDist x y) ∧
    (∀ d : Fin m → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
      |fieldPartial m (deltaJ t₀ δ) X.2.1 x d - fieldPartial m (deltaJ t₀ δ) X.2.1 y d| ≤
        Real.sqrt 2 * MSeq Λ κ (m + 1) * ZClass.zDist x y) ∧
    (∀ d : Fin m → Fin 2, ∀ x ∈ deltaJ t₀ δ, ∀ y ∈ deltaJ t₀ δ,
      |fieldPartial m (deltaJ t₀ δ) X.2.2 x d - fieldPartial m (deltaJ t₀ δ) X.2.2 y d| ≤
        Real.sqrt 2 * MSeq Λ κ (m + 1) * ZClass.zDist x y) := by
  obtain ⟨hr, hw, hf, _, hn, hlr, hlw, hlf⟩ := loc4Thm_limitBounds hm hΛ hδ hF hκ hδm hXs hlow
  exact ⟨hr, hw, hf, loc4Thm_liminf hm hΛ hδ hF hκ hδm hXs hlow, hn, hlr, hlw, hlf⟩

end CriticalCollapse.Loc4Thm171
