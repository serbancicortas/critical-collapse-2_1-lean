module

public import CriticalCollapse.Proofs.Upg277.CompositionTame

@[expose] public section
namespace CriticalCollapse.Upg277
open Set Finset

/-- Graph node C3-UPG(iv), quantitative low gauge transport
(589–591,603–608): lower source and chart tensor
caps control every lower tensor of the composed field. The coefficient
uses only the low cap and the derivative order. -/
theorem c3Upg_composition_norm_le {n : ℕ} (hn : 0 < n)
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {T : Set F} {f : F → G} {ψ : E → F} {B : ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hf : ContDiffOn ℝ n f T) (hψ : ContDiffOn ℝ n ψ S) (hm : MapsTo ψ S T)
    (hB : 1 ≤ B)
    (hF : ∀ j, 1 ≤ j → j ≤ n → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ B)
    (hG : ∀ j, 1 ≤ j → j ≤ n → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j ψ S z‖ ≤ B)
    {x : E} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ n (f ∘ ψ) S x‖ ≤
      (Fintype.card (OrderedFinpartition n):ℝ)*B^(n+1) := by
  have hB0 := zero_le_one.trans hB
  rw [iteratedFDerivWithin_comp (hf _ (hm hx)) (hψ x hx) hT hS hx hm le_rfl,
    FormalMultilinearSeries.taylorComp]
  calc _ ≤ ∑ c : OrderedFinpartition n,
      ‖c.compAlongOrderedFinpartition (iteratedFDerivWithin ℝ c.length f T (ψ x))
        (fun i => iteratedFDerivWithin ℝ (c.partSize i) ψ S x)‖ := norm_sum_le _ _
       _ ≤ ∑ _c : OrderedFinpartition n, B^(n+1) := by
         apply sum_le_sum
         intro c _
         calc _ ≤ ‖iteratedFDerivWithin ℝ c.length f T (ψ x)‖*
              ∏ i, ‖iteratedFDerivWithin ℝ (c.partSize i) ψ S x‖ := c.norm_compAlongOrderedFinpartition_le _ _
              _ ≤ B*∏ _i : Fin c.length, B := mul_le_mul
                (hF _ (c.length_pos hn) c.length_le _ (hm hx))
                (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hG _ (c.partSize_pos i) (c.partSize_le i) x hx))
                (by positivity) hB0
              _ = B^(c.length+1) := by simp only [prod_const,card_univ,Fintype.card_fin,pow_succ]; ring
              _ ≤ B^(n+1) := pow_le_pow_right₀ hB (Nat.add_le_add_right c.length_le 1)
       _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]

end CriticalCollapse.Upg277
