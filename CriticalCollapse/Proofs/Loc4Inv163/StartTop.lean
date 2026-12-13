module

public import CriticalCollapse.Proofs.Loc4Inv163.StartNorms

@[expose] public section
namespace CriticalCollapse.Loc4Inv163
open Set Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4D3 Flat _root_.CriticalCollapse.Inv

/-- Graph node LOC4-INV: `H⁰ ∈ C^{K-1}(Δ_J)` for `F ∈ C^K(J)`. -/
theorem H0_contDiffOn {t₀ δ : ℝ} (hδ : 0 < δ) {Λ : ℝ} {F : ℝ → ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hF : ContDiffOn ℝ K F (Icc t₀ (t₀ + δ))) :
    ContDiffOn ℝ (K - 1 : ℕ) (H0 Λ F t₀ δ) (deltaJ t₀ δ) := by
  have hF' : ContDiffOn ℝ (K - 1 : ℕ) (derivWithin F (Icc t₀ (t₀ + δ))) (Icc t₀ (t₀ + δ)) :=
    hF.derivWithin (uniqueDiffOn_Icc (by linarith)) (by exact_mod_cast (by omega : K - 1 + 1 ≤ K))
  have hA := (loc4A hδ hF').1
  exact (hA.pow 2).add contDiffOn_const

/-- Graph node LOC4-INV: `|H⁰|_i ≤ 2^i κ_L²` for `1 ≤ i`, `i + 1 ≤ L ≤ K`, `2 ≤ L`
(P1 with `|A[F′]|_s ≤ κ_L`, and the constant `2|Λ|` has zero seminorm). -/
theorem H0_orderNorm_le {t₀ δ : ℝ} (hδ : 0 < δ) {Λ : ℝ} {F : ℝ → ℝ} {K : ℕ}
    (hF : ContDiffOn ℝ K F (Icc t₀ (t₀ + δ))) {κ : ℕ → ℝ}
    (hκ : ∀ j, 2 ≤ j → j ≤ K → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    {i L : ℕ} (hi : 1 ≤ i) (hL2 : 2 ≤ L) (hLK : L ≤ K) (hiL : i + 1 ≤ L) :
    fieldOrderNorm i (deltaJ t₀ δ) (H0 Λ F t₀ δ) ≤ 2 ^ i * κ L ^ 2 := by
  have hc := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  set g := centreA (derivWithin F (Icc t₀ (t₀ + δ))) with hg
  have hF' : ∀ s, s + 1 ≤ K → ContDiffOn ℝ s (derivWithin F (Icc t₀ (t₀ + δ)))
      (Icc t₀ (t₀ + δ)) := fun s hs =>
    hF.derivWithin (uniqueDiffOn_Icc (by linarith)) (by exact_mod_cast hs)
  have hgs : ∀ s, s + 1 ≤ K → ContDiffOn ℝ s g (deltaJ t₀ δ) := fun s hs =>
    (loc4A hδ (hF' s hs)).1
  have hgi := hgs i (by omega)
  have hκ0 : 0 ≤ κ L := (le_max_left _ _).trans' (by norm_num) |>.trans (hκ L hL2 hLK)
  have hbd : ∀ a b, a + b ≤ i → ∀ p ∈ deltaJ t₀ δ,
      |(partialU (deltaJ t₀ δ))^[a] ((partialV (deltaJ t₀ δ))^[b] g) p| ≤ κ L := by
    intro a b hab p hp
    have hab' : ContDiffOn ℝ (a + b : ℕ) g (deltaJ t₀ δ) := hgs (a + b) (by omega)
    exact (mixed_le_orderNorm hc hu hab' hp).trans
      (orderNorm_centreA_deriv_le hδ hF hκ hL2 hLK (by omega))
  have hmul := orderNorm_mul_uniform hu hcl hgi hgi hκ0 hκ0 hbd hbd
  have hsq : (fun p : ℝ × ℝ => g p ^ 2) = fun p => g p * g p := by
    funext p; ring
  have hadd := orderNorm_add_le hc hu (f := fun p : ℝ × ℝ => g p ^ 2)
    (g := fun _ => 2 * |Λ|) (by rw [hsq]; exact hgi.mul hgi) contDiffOn_const
  rw [orderNorm_const_zero _ hi, add_zero, hsq] at hadd
  have hH : H0 Λ F t₀ δ = fun p => g p ^ 2 + 2 * |Λ| := rfl
  rw [hH]
  refine hadd.trans (hmul.trans (le_of_eq ?_))
  ring

end CriticalCollapse.Loc4Inv163
