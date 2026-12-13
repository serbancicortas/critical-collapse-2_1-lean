module

public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set RrChainB

/-- Graph nodes STRIP2-G and STRIP2-J, source trace identification
(source L.2686): weighted within-domain jets depend only
on the function's values on their closed source set. -/
theorem strip2G_hatJets_congr {S : Set ℝ} {H f g : ℝ → ℝ}
    (hfg : EqOn f g S) (k : ℕ) :
    EqOn ((hatDerivative H S)^[k] f) ((hatDerivative H S)^[k] g) S := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change Real.exp (-H x)*derivWithin ((hatDerivative H S)^[k] f) S x =
      Real.exp (-H x)*derivWithin ((hatDerivative H S)^[k] g) S x
    rw [derivWithin_congr ih (ih hx)]

/-- Graph nodes STRIP2-G and STRIP2-J, whole-cone versus negative-cone
jet identification (source L.2686): restricting classical
source data and their weighted derivatives to a smaller closed interval
preserves all jets through the available order, including the new zero
endpoint. The source regularity supplies every differentiability step. -/
theorem strip2G_hatJets_restrict {n k : ℕ} {S T : Set ℝ} {H f : ℝ → ℝ}
    (hsub : S ⊆ T) (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hH : ContDiffOn ℝ n H T) (hf : ContDiffOn ℝ n f T) (hk : k ≤ n) :
    EqOn ((hatDerivative H S)^[k] f) ((hatDerivative H T)^[k] f) S := by
  induction k generalizing n f with
  | zero => intro x hx; rfl
  | succ k ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have hf' : ContDiffOn ℝ m (derivWithin f T) T :=
      hf.derivWithin hT (by norm_num)
    have hH' : ContDiffOn ℝ m H T := hH.of_le (by norm_num)
    have hnext : ContDiffOn ℝ m (hatDerivative H T f) T :=
      hH'.neg.exp.mul hf'
    have heq : EqOn (hatDerivative H S f) (hatDerivative H T f) S := by
      intro x hx
      change Real.exp (-H x)*derivWithin f S x = Real.exp (-H x)*derivWithin f T x
      rw [derivWithin_subset hsub (hS x hx)
        (hf.differentiableOn (by norm_num) x (hsub hx))]
    intro x hx
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact (strip2G_hatJets_congr heq k hx).trans (ih hH' hnext (by omega) hx)

end CriticalCollapse.RrChainD
