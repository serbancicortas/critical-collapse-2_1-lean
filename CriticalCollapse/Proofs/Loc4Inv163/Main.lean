module

public import CriticalCollapse.Proofs.Loc4Inv163.StartMain

@[expose] public section
namespace CriticalCollapse.Loc4Inv163
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4D3 Flat _root_.CriticalCollapse.Inv

/-- Graph node LOC4-INV, contract v2: for `K ≥ 3`, `F ∈ C^K(J)`,
`J = [t₀, t₀+δ]` with `0 < δ` and `δ ≤ min(δ^(2), δ_3, ..., δ_K)`, the fixed-point map `Φ` maps
the high-order ball `B_K` into itself and the starting iterate `X⁽⁰⁾` lies in `B_K`.
The constants are those of LOC4-INV#constants (`bigM`, `MSeq`, `deltaUpTo` with the landed GT-CT-14
threshold `delta14`), with `Λ < 0` and `κ_j ≥ max(1, ‖F‖_{C^j(J)})` non-decreasing (`2 ≤ j ≤ K`)
as in the node's constants setting. -/
theorem loc4Inv {K : ℕ} (hK : 3 ≤ K) {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hF : ContDiffOn ℝ K F (Icc t₀ (t₀ + δ)))
    (hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ K → κ i ≤ κ j)
    (hκ : ∀ j, 2 ≤ j → j ≤ K → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hδK : δ ≤ deltaUpTo GtCt14.delta14 Λ κ K) :
    gtCt14Map Λ t₀ δ F '' highOrderBall Λ t₀ δ κ F K ⊆ highOrderBall Λ t₀ δ κ F K ∧
      X0 Λ F t₀ δ ∈ highOrderBall Λ t₀ δ κ F K := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact loc4Inv_invariance hK hΛ hδ hF hκ hδK hX
  · have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) :=
      hF.of_le (by exact_mod_cast (by omega : 2 ≤ K))
    have hκ2 : fC2Norm t₀ δ F ≤ κ 2 := (le_max_right _ _).trans (hκ 2 le_rfl (by omega))
    have hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ bigM Λ κ := by
      have := fC2Norm_nonneg t₀ δ F
      simp only [bigM]
      nlinarith
    have hδ1 : δ ≤ 1 := by
      have := hδK.trans (deltaUpTo_le GtCt14.delta14 Λ κ K).1
      unfold delta2 at this
      exact this.trans (min_le_left _ _)
    obtain ⟨hr, hω, hφ⟩ := X0_regular (Λ := Λ) hδ hK hF
    exact ⟨X0_mem_ball hδ hδ1 hF2 hM, hr, hω, hφ, fun j hj3 hjK =>
      X0_top_le hδ hδ1 hF hκ hκmono hj3 hjK⟩

end CriticalCollapse.Loc4Inv163
