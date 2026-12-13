module

public import CriticalCollapse.Proofs.GGGou2.Identities

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P66-JAC (P66-CLOSE §2.2): a closed outgoing
slice of a background domain carries exactly its frozen transverse
jets. The ambient domain need not be rectangular; the slice may cross
the matched interface at zero. -/
theorem sourceSlice_partialV_jets {D : Set (ℝ × ℝ)} {S : Set ℝ}
    (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S) {b : ℝ}
    (hmap : MapsTo (fun v => (b,v)) S D) {k : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ k f D) :
    ∀ j ≤ k, ∀ v ∈ S,
      iteratedDerivWithin j (fun v => f (b,v)) S v = ((partialV D)^[j] f) (b,v) := by
  intro j hj
  induction j with
  | zero => intro v hv; rfl
  | succ j ih =>
    have hfj : ContDiffOn ℝ 1 ((partialV D)^[j] f) D :=
      Calc.contDiffOn_iterate_partialV hD j 1
        (hf.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))
    have heq : EqOn (iteratedDerivWithin j (fun v => f (b,v)) S)
        (fun v => ((partialV D)^[j] f) (b,v)) S := ih (by omega)
    intro v hv
    rw [iteratedDerivWithin_succ,derivWithin_congr heq (heq hv),
      Function.iterate_succ_apply']
    have hd := (hfj.differentiableOn one_ne_zero (b,v) (hmap hv)).hasFDerivWithinAt
    have hs : HasDerivWithinAt (fun z : ℝ => (b,z)) (0,1) S v :=
      ((hasDerivAt_const v b).prodMk (hasDerivAt_id v)).hasDerivWithinAt
    exact (hd.comp_hasDerivWithinAt v hs hmap).derivWithin (hS v hv)

end CriticalCollapse.P66ExtA
