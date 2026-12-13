module

public import CriticalCollapse.Proofs.Upg277.TaylorTame

@[expose] public section
namespace CriticalCollapse.Upg277
open Set

/-- Graph node C3-UPG(iv), numerical C3X-GC composition calculus
(619–622): Faà di Bruno on the actual closed
domains gives a linear high-order increment bound. Every derivative
is taken within its source domain; the arbitrary nonnegative weight
permits both summands of the scalar Z seminorm. -/
theorem c3Upg_composition_tame_weighted {n : ℕ} (hn : 3 ≤ n)
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set E} {T : Set F} {f : F → G} {ψ : E → F}
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hf : ContDiffOn ℝ n f T) (hψ : ContDiffOn ℝ n ψ S) (hm : MapsTo ψ S T)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {B A w d : ℝ} (hB : 1 ≤ B) (hA : B ≤ A) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hflow : ∀ j, 1 ≤ j → j < n → ‖iteratedFDerivWithin ℝ j f T (ψ x)‖ ≤ B)
    (hψlow : ∀ j, 1 ≤ j → j < n →
      ‖iteratedFDerivWithin ℝ j ψ S x‖ ≤ B ∧ ‖iteratedFDerivWithin ℝ j ψ S y‖ ≤ B)
    (hftop : ‖iteratedFDerivWithin ℝ n f T (ψ x)‖ ≤ A)
    (hψtop : ‖iteratedFDerivWithin ℝ n ψ S x‖ ≤ A ∧ ‖iteratedFDerivWithin ℝ n ψ S y‖ ≤ A)
    (hfΔ : ∀ j, 1 ≤ j → j ≤ n →
      ‖iteratedFDerivWithin ℝ j f T (ψ x)-iteratedFDerivWithin ℝ j f T (ψ y)‖*w ≤ A*d)
    (hψΔ : ∀ j, 1 ≤ j → j ≤ n →
      ‖iteratedFDerivWithin ℝ j ψ S x-iteratedFDerivWithin ℝ j ψ S y‖*w ≤ A*d)
    (hf1 : ‖iteratedFDerivWithin ℝ 1 f T (ψ x)-iteratedFDerivWithin ℝ 1 f T (ψ y)‖*w ≤ B*d)
    (hψ1 : ‖iteratedFDerivWithin ℝ 1 ψ S x-iteratedFDerivWithin ℝ 1 ψ S y‖*w ≤ B*d) :
    ‖iteratedFDerivWithin ℝ n (f ∘ ψ) S x-iteratedFDerivWithin ℝ n (f ∘ ψ) S y‖*w ≤
      (Fintype.card (OrderedFinpartition n):ℝ)*((n:ℝ)+1)*B^n*A*d := by
  rw [iteratedFDerivWithin_comp (hf _ (hm hx)) (hψ x hx) hT hS hx hm le_rfl,
    iteratedFDerivWithin_comp (hf _ (hm hy)) (hψ y hy) hT hS hy hm le_rfl]
  exact c3Upg_taylorComp_tame_weighted hn _ _ _ _ hB hA hw hd hflow hψlow hftop hψtop hfΔ hψΔ hf1 hψ1

/-- Graph node C3-UPG(iv), lower-jet difference bound for C3X-GC
: convexity and the next-jet supremum control
each lower tensor increment, with no compact derivative cap chosen. -/
theorem c3Upg_tensor_increment_le {n : ℕ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {f : E → F} {C : ℝ}
    (hS : UniqueDiffOn ℝ S) (hc : Convex ℝ S)
    (hf : ContDiffOn ℝ (n+1 : ℕ) f S)
    (hC : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ (n+1) f S z‖ ≤ C)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖iteratedFDerivWithin ℝ n f S x-iteratedFDerivWithin ℝ n f S y‖ ≤ C*‖x-y‖ := by
  apply hc.norm_image_sub_le_of_norm_fderivWithin_le
    (hf.differentiableOn_iteratedFDerivWithin (m := n) (by exact_mod_cast Nat.lt_succ_self n) hS) ?_ hy hx
  intro z hz
  rw [norm_fderivWithin_iteratedFDerivWithin]
  exact hC z hz

end CriticalCollapse.Upg277
