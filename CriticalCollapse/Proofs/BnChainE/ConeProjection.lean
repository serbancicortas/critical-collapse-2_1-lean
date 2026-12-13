module

public import CriticalCollapse.Proofs.BnChainE.ConeJetTransfer

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BND-THMp, scalar coordinates of closed-cone jets
. Fixed linear projections commute
with every within-interval derivative allowed by the regularity. -/
theorem bndThmp_iterated_projection
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {S : Set ℝ} {k j : ℕ} {x : ℝ}
    (ℓ : E →L[ℝ] F) (hf : ContDiffOn ℝ k f S)
    (hS : UniqueDiffOn ℝ S) (hx : x ∈ S) (hj : j ≤ k) :
    iteratedDerivWithin j (fun x => ℓ (f x)) S x =
      ℓ (iteratedDerivWithin j f S x) := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  exact congrArg (fun A => A (fun _ => 1))
    (ℓ.iteratedFDerivWithin_comp_left (hf x hx) hS hx (by exact_mod_cast hj))

/-- Graph node BND-THMp, scalar cone-jet limits
. The vector field's tangential
jet convergence gives radius and scalar convergence by continuous
linear projection. Eventual regularity on the common interval is
sufficient; no projected convergence is an additional input. -/
theorem bndThmp_projected_jet_limit
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {fn : ℕ → ℝ → E} {f : ℝ → E} {a b : ℝ}
    (ℓ : E →L[ℝ] F) (hab : a < b)
    (hfn : ∀ᶠ n in atTop, ContDiffOn ℝ 2 (fn n) (Icc a b))
    (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hlim : ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fn n) (Icc a b))
      (iteratedDerivWithin j f (Icc a b)) atTop (Icc a b)) :
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j (fun x => ℓ (fn n x)) (Icc a b))
      (iteratedDerivWithin j (fun x => ℓ (f x)) (Icc a b)) atTop (Icc a b) := by
  intro j hj
  have hl := ℓ.uniformContinuous.comp_tendstoUniformlyOn (hlim j hj)
  have hr : EqOn (fun x => ℓ (iteratedDerivWithin j f (Icc a b) x))
      (iteratedDerivWithin j (fun x => ℓ (f x)) (Icc a b)) (Icc a b) :=
    fun x hx => (bndThmp_iterated_projection ℓ hf (uniqueDiffOn_Icc hab) hx hj).symm
  apply (hl.congr_right hr).congr
  filter_upwards [hfn] with n hn x hx
  exact (bndThmp_iterated_projection ℓ hn (uniqueDiffOn_Icc hab) hx hj).symm

end CriticalCollapse.BnChainE
