module

public import CriticalCollapse.Proofs.RrChainC.DTTrace

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set DoubleNull GammaCe

/-- Graph nodes STRIP2-G and STRIP2-J, closed-edge derivative
identification (source L.2697--2719): every available classical
jet of a cone trace equals the corresponding frozen partialV iterate,
including the fourth radius jet and both closed endpoints. -/
theorem strip2G_traceJets {n k : ℕ} {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u a b : ℝ} (hab : a < b) (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ n f D) (hcone : ∀ V ∈ Icc a b, (u,V) ∈ D)
    (hk : k ≤ n) :
    ∀ V ∈ Icc a b, iteratedDerivWithin k (fun x => f (u,x)) (Icc a b) V =
      ((partialV D)^[k] f) (u,V) := by
  induction k generalizing n f with
  | zero => intro V hV; rfl
  | succ k ih =>
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have hf1 : ContDiffOn ℝ m (partialV D f) D :=
      contDiffOn_partialV (n := (m : ℕ∞))
        (by convert hf using 1; norm_cast) hD
    have heq : EqOn (derivWithin (fun x => f (u,x)) (Icc a b))
        (fun x => partialV D f (u,x)) (Icc a b) := by
      intro x hx
      exact (trace_hasDerivWithinAt hcone
        (hf.differentiableOn (by norm_num) _ (hcone x hx))).derivWithin
          (uniqueDiffOn_Icc hab x hx)
    intro V hV
    rw [iteratedDerivWithin_succ',Function.iterate_succ_apply]
    exact (iteratedDerivWithin_congr (n := k) heq hV).trans
      (ih hf1 (by omega) V hV)

end CriticalCollapse.RrChainD
