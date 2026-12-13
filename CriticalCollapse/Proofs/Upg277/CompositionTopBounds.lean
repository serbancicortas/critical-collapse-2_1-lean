module

public import CriticalCollapse.Proofs.Upg277.CompositionLowBounds
public import CriticalCollapse.Proofs.Upg277.PartitionTame

@[expose] public section
namespace CriticalCollapse.Upg277
open Set Finset

/-- Graph node C3-UPG(iv), tame top supremum under gauge transport
(619–622): at order n at least two, the source
and chart top jets never multiply each other. All remaining factors
are low, so the top composed supremum is linear in their common cap. -/
theorem c3Upg_composition_top_norm_tame {n : ℕ} (hn : 2 ≤ n)
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {T : Set F} {f : F → G} {ψ : E → F} {B A : ℝ}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hf : ContDiffOn ℝ n f T) (hψ : ContDiffOn ℝ n ψ S) (hm : MapsTo ψ S T)
    (hB : 1 ≤ B) (hBA : B ≤ A)
    (hF : ∀ j, 1 ≤ j → j < n → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j f T z‖ ≤ B)
    (hG : ∀ j, 1 ≤ j → j < n → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j ψ S z‖ ≤ B)
    (hFn : ∀ z ∈ T, ‖iteratedFDerivWithin ℝ n f T z‖ ≤ A)
    (hGn : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ n ψ S z‖ ≤ A)
    {x : E} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ n (f ∘ ψ) S x‖ ≤
      (Fintype.card (OrderedFinpartition n):ℝ)*B^n*A := by
  have hB0 := zero_le_one.trans hB
  have hA : 1 ≤ A := hB.trans hBA
  have hA0 := zero_le_one.trans hA
  rw [iteratedFDerivWithin_comp (hf _ (hm hx)) (hψ x hx) hT hS hx hm le_rfl,
    FormalMultilinearSeries.taylorComp]
  calc _ ≤ ∑ c : OrderedFinpartition n,
      ‖c.compAlongOrderedFinpartition (iteratedFDerivWithin ℝ c.length f T (ψ x))
        (fun i => iteratedFDerivWithin ℝ (c.partSize i) ψ S x)‖ := norm_sum_le _ _
       _ ≤ ∑ _c : OrderedFinpartition n, B^n*A := by
         apply sum_le_sum
         intro c _
         apply (c.norm_compAlongOrderedFinpartition_le _ _).trans
         by_cases hcn : c.length=n
         · have hprod : ∏ i, ‖iteratedFDerivWithin ℝ (c.partSize i) ψ S x‖ ≤ B^n := by
             calc _ ≤ ∏ _i : Fin c.length, B := prod_le_prod₀ (fun _ _ => norm_nonneg _)
                    (fun i _ => by rw [c3Upg_partition_atomic_sizes c hcn i]; exact hG 1 le_rfl (by omega) x hx)
                  _ = B^n := by simp only [prod_const,card_univ,Fintype.card_fin,hcn]
           have hqn : ‖iteratedFDerivWithin ℝ c.length f T (ψ x)‖ ≤ A := by rw [hcn]; exact hFn _ (hm hx)
           exact (mul_le_mul hqn hprod (by positivity) hA0).trans_eq (mul_comm _ _)
         · by_cases hc1 : c.length=1
           · have hprod : ∏ i, ‖iteratedFDerivWithin ℝ (c.partSize i) ψ S x‖ ≤ A := by
               calc _ ≤ ∏ _i : Fin c.length, A := by
                      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
                      intro i _
                      by_cases hi : c.partSize i=n
                      · rw [hi]; exact hGn x hx
                      · exact (hG _ (c.partSize_pos i) (lt_of_le_of_ne (c.partSize_le i) hi) x hx).trans hBA
                    _ = A := by simp only [prod_const,card_univ,Fintype.card_fin,hc1,pow_one]
             have hq := hF c.length (by omega) (lt_of_le_of_ne c.length_le hcn) _ (hm hx)
             exact (mul_le_mul hq hprod (by positivity) hB0).trans
               (mul_le_mul_of_nonneg_right (le_trans (by simp : B ≤ B^1)
                 (pow_le_pow_right₀ hB (by omega))) hA0)
           · have hprod : ∏ i, ‖iteratedFDerivWithin ℝ (c.partSize i) ψ S x‖ ≤ B^c.length := by
               calc _ ≤ ∏ _i : Fin c.length, B := by
                      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
                      intro i _
                      have hs := c3Upg_partition_size_add_length c i
                      have hc0 := c.length_pos (by omega)
                      exact hG _ (c.partSize_pos i) (by omega) x hx
                    _ = _ := by simp only [prod_const,card_univ,Fintype.card_fin]
             have hq := hF c.length (c.length_pos (by omega)) (lt_of_le_of_ne c.length_le hcn) _ (hm hx)
             calc _ ≤ B*B^c.length := mul_le_mul hq hprod (by positivity) hB0
                  _ = B^(c.length+1) := by rw [pow_succ]; ring
                  _ ≤ B^n := pow_le_pow_right₀ hB (by have hh := c.length_le; omega)
                  _ ≤ B^n*A := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ B^n)
       _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; ring

end CriticalCollapse.Upg277
