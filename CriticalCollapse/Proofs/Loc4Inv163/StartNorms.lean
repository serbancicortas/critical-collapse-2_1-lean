module

public import CriticalCollapse.Proofs.Loc4Inv163.Zero

@[expose] public section
namespace CriticalCollapse.Loc4Inv163
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4D3 Flat _root_.CriticalCollapse.Inv

/-- Graph node LOC4-INV: `|F′|_l = |F|_{l+1}` on `J`. -/
theorem semi_derivWithin (t₀ δ : ℝ) (F : ℝ → ℝ) (l : ℕ) :
    flatIntervalOrderSemi t₀ δ l (derivWithin F (Icc t₀ (t₀ + δ))) =
      flatIntervalOrderSemi t₀ δ (l + 1) F := by
  unfold flatIntervalOrderSemi
  rw [iteratedDerivWithin_succ']

/-- Graph node LOC4-INV: for `2 ≤ L ≤ K` and `s + 1 ≤ L`, the order-`s`
seminorm of `A[F′]` is at most `κ_L` (LOC4-A with `|F′|_s = |F|_{s+1} ≤ ‖F‖_{C^L}`). -/
theorem orderNorm_centreA_deriv_le {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {K : ℕ}
    (hF : ContDiffOn ℝ K F (Icc t₀ (t₀ + δ))) {κ : ℕ → ℝ}
    (hκ : ∀ j, 2 ≤ j → j ≤ K → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    {L s : ℕ} (hL2 : 2 ≤ L) (hLK : L ≤ K) (hs : s + 1 ≤ L) :
    fieldOrderNorm s (deltaJ t₀ δ) (centreA (derivWithin F (Icc t₀ (t₀ + δ)))) ≤ κ L := by
  have hF' : ContDiffOn ℝ s (derivWithin F (Icc t₀ (t₀ + δ))) (Icc t₀ (t₀ + δ)) :=
    hF.derivWithin (uniqueDiffOn_Icc (by linarith)) (by exact_mod_cast (by omega : s + 1 ≤ K))
  refine (loc4Tame_freeBound hδ hF').trans ?_
  rw [semi_derivWithin]
  exact (semi_le_cm hδ (hF.of_le (by exact_mod_cast hLK)) hs).trans
    ((le_max_right _ _).trans (hκ L hL2 hLK))

end CriticalCollapse.Loc4Inv163
