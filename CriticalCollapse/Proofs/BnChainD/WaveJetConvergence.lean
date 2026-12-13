module

public import CriticalCollapse.Proofs.BnChainD.ScalarSecondUpgrade
public import CriticalCollapse.Proofs.BnChainA.IntegralLimit
public import CriticalCollapse.Proofs.BnChainA.ScalarUpgrade

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14

/-- Graph node BNC09-06: first-order
forcing convergence and the prescribed pure second edge jets give
C2 convergence of a wave field on the whole closed rectangle. -/
theorem bnc0906_wave_c2_convergence {a b d e : ℝ} (hab : a ≠ b) (hde : d ≠ e)
    {fn Hn : ℕ → ℝ × ℝ → ℝ} {f H : ℝ × ℝ → ℝ} {EU EV : ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (uIcc a b ×ˢ uIcc d e))
    (hHn : ∀ n, ContDiffOn ℝ 1 (Hn n) (uIcc a b ×ˢ uIcc d e))
    (hH : ContDiffOn ℝ 1 H (uIcc a b ×ˢ uIcc d e))
    (heq : ∀ n, EqOn (partialU (uIcc a b ×ˢ uIcc d e)
      (partialV (uIcc a b ×ˢ uIcc d e) (fn n))) (Hn n) (uIcc a b ×ˢ uIcc d e))
    (lf : UniformJetLimit 1 (uIcc a b ×ˢ uIcc d e) fn f)
    (lH : UniformJetLimit 1 (uIcc a b ×ˢ uIcc d e) Hn H)
    (lU : TendstoUniformlyOn (fun n => iteratedDerivWithin 2 (fun u => fn n (u,d)) (uIcc a b)) EU atTop (uIcc a b))
    (lV : TendstoUniformlyOn (fun n => iteratedDerivWithin 2 (fun v => fn n (a,v)) (uIcc d e)) EV atTop (uIcc d e)) :
    ContDiffOn ℝ 2 f (uIcc a b ×ˢ uIcc d e) ∧ UniformJetLimit 2 (uIcc a b ×ˢ uIcc d e) fn f := by
  have hv : Convex ℝ (uIcc a b ×ˢ uIcc d e) := (convex_uIcc _ _).prod (convex_uIcc _ _)
  have hi := GGGou2.rectangle_interior_nonempty hab hde
  have hu := uniqueDiffOn_convex hv hi
  have hcl : uIcc a b ×ˢ uIcc d e ⊆ closure (interior (uIcc a b ×ˢ uIcc d e)) := by
    rw [hv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩⟩ := BnChainA.bnc09RpLoc_wave_pure_limits (k := 1)
    hab hde hfn hfn hHn hH heq lH lU lV
  have hUV : UniformCauchySeqOn (fun n => partialU (uIcc a b ×ˢ uIcc d e)
      (partialV (uIcc a b ×ˢ uIcc d e) (fn n))) atTop (uIcc a b ×ˢ uIcc d e) :=
    (lH.1.congr (Eventually.of_forall (fun n p hp => (heq n hp).symm))).uniformCauchySeqOn
  exact bnc0906_c2_of_second_cauchy hv hu hcl hfn lf
    (by simpa only [Function.iterate_succ_apply,Function.iterate_zero,Function.id_def] using hU.uniformCauchySeqOn)
    hUV
    (by simpa only [Function.iterate_succ_apply,Function.iterate_zero,Function.id_def] using hV.uniformCauchySeqOn)

/-- Graph node BNC09-06: second-order wave
forcing and the prescribed pure third edge jets give convergence
of ALL radius third jets, including the mixed orders and vertices. -/
theorem bnc0906_wave_c3_convergence {a b d e : ℝ} (hab : a ≠ b) (hde : d ≠ e)
    {fn Hn : ℕ → ℝ × ℝ → ℝ} {f H : ℝ × ℝ → ℝ} {EU EV : ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ 3 (fn n) (uIcc a b ×ˢ uIcc d e))
    (hHn : ∀ n, ContDiffOn ℝ 2 (Hn n) (uIcc a b ×ˢ uIcc d e))
    (hH : ContDiffOn ℝ 2 H (uIcc a b ×ˢ uIcc d e))
    (heq : ∀ n, EqOn (partialU (uIcc a b ×ˢ uIcc d e)
      (partialV (uIcc a b ×ˢ uIcc d e) (fn n))) (Hn n) (uIcc a b ×ˢ uIcc d e))
    (lf : UniformJetLimit 2 (uIcc a b ×ˢ uIcc d e) fn f)
    (lH : UniformJetLimit 2 (uIcc a b ×ˢ uIcc d e) Hn H)
    (lU : TendstoUniformlyOn (fun n => iteratedDerivWithin 3 (fun u => fn n (u,d)) (uIcc a b)) EU atTop (uIcc a b))
    (lV : TendstoUniformlyOn (fun n => iteratedDerivWithin 3 (fun v => fn n (a,v)) (uIcc d e)) EV atTop (uIcc d e)) :
    ContDiffOn ℝ 3 f (uIcc a b ×ˢ uIcc d e) ∧ UniformJetLimit 3 (uIcc a b ×ˢ uIcc d e) fn f := by
  let Q := uIcc a b ×ˢ uIcc d e
  have hv : Convex ℝ Q := (convex_uIcc _ _).prod (convex_uIcc _ _)
  have hi := GGGou2.rectangle_interior_nonempty hab hde
  have hu : UniqueDiffOn ℝ Q := uniqueDiffOn_convex hv hi
  have hcl : Q ⊆ closure (interior Q) := by
    rw [hv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩⟩ := BnChainA.bnc09RpLoc_wave_pure_limits (k := 2)
    hab hde hfn (fun n => (hfn n).of_le (by norm_num)) hHn hH heq lH lU lV
  have hUUV : TendstoUniformlyOn (fun n => partialU Q (partialU Q (partialV Q (fn n))))
      (partialU Q H) atTop Q :=
    lH.2.1.1.congr (Eventually.of_forall (fun n p hp => (Calc.partialU_congr (heq n) hp).symm))
  have hUVV : TendstoUniformlyOn (fun n => partialU Q (partialV Q (partialV Q (fn n))))
      (partialV Q H) atTop Q := by
    apply lH.2.2.1.congr (Eventually.of_forall ?_)
    intro n p hp
    have hcomm := GGGou2.wordPartial_eq_canonical hu hcl [false,true,false] (hfn n) (by simp) hp
    have he : partialV Q (partialU Q (partialV Q (fn n))) p=
        partialU Q (partialV Q (partialV Q (fn n))) p := by
      simpa [GGGou2.wordPartial,Function.iterate_succ_apply] using hcomm
    exact (Calc.partialV_congr (heq n) hp).symm.trans he
  exact BnChainA.bnc09RpLoc_scalar_C3_of_third_cauchy hv hu hcl hfn lf
    (by simpa only [Function.iterate_succ_apply,Function.iterate_zero,Function.id_def] using hU.uniformCauchySeqOn)
    hUUV.uniformCauchySeqOn hUVV.uniformCauchySeqOn
    (by simpa only [Function.iterate_succ_apply,Function.iterate_zero,Function.id_def] using hV.uniformCauchySeqOn)

end CriticalCollapse.BnChainD
