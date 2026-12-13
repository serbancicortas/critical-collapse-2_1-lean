module

public import CriticalCollapse.Proofs.BnChainD.BulkInitialValues

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology DoubleNull

/-- Graph node BNC09-07: the actual scalar
and log-lapse second-u fields are jointly equicontinuous on the
closed shifted strip, from the lower rows, second-order size bounds
and the uniform initial limits supplied by BNC09-06. Initial-jet
continuity follows from the solution itself and initial
equicontinuity is derived internally. Neither an initial third-u
bound nor unknown second-jet equicontinuity is assumed. -/
theorem bnc0907_actual_bulk_from_initial_limits {a b H δ ρ C L M Λ : ℝ}
    {D : ℕ → Set (ℝ × ℝ)} {Ω r φ : ℕ → ℝ × ℝ → ℝ}
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hs : ∀ n, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n))
    (hcl : ∀ n, D n ⊆ closure (interior (D n)))
    (hmap : ∀ n, ∀ u ∈ Icc a b,
      MapsTo (fun t => (u,u+δ+t)) (Icc 0 H) (D n))
    (hbound : ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ‖bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (p.1,p.1+δ+p.2)‖ ≤ C ∧
      ρ ≤ r n (p.1,p.1+δ+p.2))
    (hLip : ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H, ∀ q ∈ Icc a b ×ˢ Icc 0 H,
      dist (bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (p.1,p.1+δ+p.2))
        (bnc0907LowerJet (D n) (Ω n) (r n) (φ n) (q.1,q.1+δ+q.2)) ≤ L*dist p q)
    (hsecond : ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      |partialU (D n) (partialU (D n) (φ n)) (p.1,p.1+δ+p.2)| ≤ M ∧
      |partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z)))
        (p.1,p.1+δ+p.2)| ≤ M)
    {initialφ initialω : ℝ → ℝ}
    (lφ : TendstoUniformlyOn
      (fun n u => partialU (D n) (partialU (D n) (φ n)) (u,u+δ))
      initialφ atTop (Icc a b))
    (lω : TendstoUniformlyOn
      (fun n u => partialU (D n) (partialU (D n) (fun q => Real.log (Ω n q))) (u,u+δ))
      initialω atTop (Icc a b)) :
    (∀ ε > 0, ∃ η > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < η →
      |partialU (D n) (partialU (D n) (φ n)) (p.1,p.1+δ+p.2)-
        partialU (D n) (partialU (D n) (φ n)) (q.1,q.1+δ+q.2)| < ε) ∧
    (∀ ε > 0, ∃ η > 0, ∀ n, ∀ p ∈ Icc a b ×ˢ Icc 0 H,
      ∀ q ∈ Icc a b ×ˢ Icc 0 H, dist p q < η →
      |partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (p.1,p.1+δ+p.2)-
        partialU (D n) (partialU (D n) (fun z => Real.log (Ω n z))) (q.1,q.1+δ+q.2)| < ε) := by
  by_cases hH : 0 ≤ H
  · have cφ (n : ℕ) : ContinuousOn
        (fun u => partialU (D n) (partialU (D n) (φ n)) (u,u+δ)) (Icc a b) := by
      have reg := contDiffOn_partialU (n := 1)
        (contDiffOn_partialU (n := 2) (hs n).2.2.2.2.1 (hs n).2.1) (hs n).2.1
      exact reg.continuousOn.comp (by fun_prop)
        (fun u hu => by simpa only [add_zero] using hmap n u hu ⟨le_rfl,hH⟩)
    have cω (n : ℕ) : ContinuousOn
        (fun u => partialU (D n) (partialU (D n) (fun q => Real.log (Ω n q))) (u,u+δ)) (Icc a b) := by
      have cw : ContDiffOn ℝ 3 (fun q => Real.log (Ω n q)) (D n) :=
        (hs n).2.2.1.log (fun q hq => ((hs n).2.2.2.2.2.1 q hq).ne')
      have reg := contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) cw (hs n).2.1) (hs n).2.1
      exact reg.continuousOn.comp (by fun_prop)
        (fun u hu => by simpa only [add_zero] using hmap n u hu ⟨le_rfl,hH⟩)
    exact bnc0907_actual_bulk_rows hρ hC hL hM hs hcl hmap hbound hLip hsecond
      (bnc0907_initial_pair cφ cω lφ lω)
  · constructor
    all_goals
      intro ε _
      refine ⟨1,zero_lt_one,?_⟩
      intro n p hp
      exact (hH (hp.2.1.trans hp.2.2)).elim

end CriticalCollapse.BnChainD
