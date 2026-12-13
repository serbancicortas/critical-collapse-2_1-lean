module

public import CriticalCollapse.Proofs.RrChainB.ChartInverse

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set DoubleNull RrChainB

/-- Graph nodes STRIP2-G and STRIP2-J, outgoing-chart identification
(source L.2686 and STRIP2J-CLOSE section 2.1): every available classical
closed-interval derivative in the actual inverse chart is the iterated
weighted source derivative. This includes one-sided endpoint derivatives
at every order, with no independently assumed chart jets. -/
theorem strip2G_chartJets {n k : ℕ} {H w fi f : ℝ → ℝ} {S J : Set ℝ}
    (hn : 1 ≤ n) (hd : IsIncrDiffeoOn n w fi S J)
    (hJac : ∀ x ∈ S, derivWithin w S x = Real.exp (H x))
    (hf : ContDiffOn ℝ n f S) (hk : k ≤ n) :
    ∀ x ∈ S, iteratedDerivWithin k (f ∘ fi) J (w x) =
      ((hatDerivative H S)^[k] f) x := by
  have hF : ContDiffOn ℝ n (f ∘ fi) J := hf.comp hd.contDiffOn_inv hd.mapsTo_inv
  induction k with
  | zero =>
    intro x hx
    simp only [iteratedDerivWithin_zero,Function.iterate_zero_apply,Function.comp_apply,
      hd.leftInvOn hx]
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have hi := ih hk'
    intro x hx
    have hdf := hF.differentiableOn_iteratedDerivWithin
      (m := k) (by exact_mod_cast (show k < n by omega)) hd.uniqueDiffOn'
    have hcomp := (hdf (w x) (hd.mapsTo hx)).hasDerivWithinAt.comp x
      (hd.hasDerivWithinAt hn hx) hd.mapsTo
    have heq : EqOn (fun t => iteratedDerivWithin k (f ∘ fi) J (w t))
        ((hatDerivative H S)^[k] f) S := hi
    have hder := hcomp.derivWithin (hd.uniqueDiffOn x hx)
    rw [hJac x hx] at hder
    rw [iteratedDerivWithin_succ,Function.iterate_succ_apply']
    change derivWithin (iteratedDerivWithin k (f ∘ fi) J) J (w x) =
      Real.exp (-H x)*derivWithin ((hatDerivative H S)^[k] f) S x
    rw [← derivWithin_congr heq (heq hx)]
    change derivWithin (iteratedDerivWithin k (f ∘ fi) J) J (w x) =
      Real.exp (-H x)*derivWithin (iteratedDerivWithin k (f ∘ fi) J ∘ w) S x
    rw [hder,Real.exp_neg]
    field_simp

end CriticalCollapse.RrChainD
