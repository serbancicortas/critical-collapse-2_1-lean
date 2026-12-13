module

public import Mathlib
public import CriticalCollapse.Proofs.DoubleNull.Diffeo

@[expose] public section

/-!
# Constructor for `IsIncrDiffeoOn`: the one-dimensional inverse function theorem on an interval

Consumer bridge requested by (note N1), used by GT-33 (
L.906-933): a `C^m` function (`m ≥ 1`) with positive within-interval derivative on a nondegenerate
interval `I` is an increasing `C^m` diffeomorphism of `I` onto `f '' I`, with inverse
`invFunOn f I`.
-/

namespace CriticalCollapse
namespace Model2

open Set Filter Topology DoubleNull

/-- A function with positive within-interval derivative on an interval is strictly increasing. -/
lemma strictMonoOn_of_derivWithin_pos {f : ℝ → ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ContinuousOn f I) (hpos : ∀ x ∈ I, 0 < derivWithin f I x) : StrictMonoOn f I := by
  refine strictMonoOn_of_deriv_pos hI.convex hc (fun x hx => ?_)
  have hmem : I ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
  rw [← derivWithin_of_mem_nhds hmem]
  exact hpos x (interior_subset hx)

/-- ** N1 constructor.** If `f` is `C^m` (`m ≥ 1`) on a nondegenerate interval `I` with
`f' > 0` there (derivative within `I`, one-sided at endpoints), then `f` is an increasing `C^m`
diffeomorphism of `I` onto the interval `f '' I`, with inverse `invFunOn f I`. -/
theorem isIncrDiffeoOn_of_contDiffOn_derivWithin_pos {m : ℕ} {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hnt : I.Nontrivial) (hf : ContDiffOn ℝ m f I) (hm : 1 ≤ m)
    (hpos : ∀ x ∈ I, 0 < derivWithin f I x) :
    IsIncrDiffeoOn m f (Function.invFunOn f I) I (f '' I) := by
  have hU : UniqueDiffOn ℝ I := IsIncrDiffeoOn.uniqueDiffOn_of_nontrivial hI hnt
  have hc : ContinuousOn f I := hf.continuousOn
  have hmono : StrictMonoOn f I := strictMonoOn_of_derivWithin_pos hI hc hpos
  have hI' : (f '' I).OrdConnected := (hI.isPreconnected.image f hc).ordConnected
  set fi := Function.invFunOn f I with hfi_def
  have hsurj : SurjOn f I (f '' I) := surjOn_image f I
  have hmaps' : MapsTo fi (f '' I) I := hsurj.mapsTo_invFunOn
  have hleft : LeftInvOn fi f I := hmono.injOn.leftInvOn_invFunOn
  have hright : RightInvOn fi f (f '' I) := hsurj.rightInvOn_invFunOn
  -- continuity of the inverse, via the order isomorphism `I ≃o f '' I`
  have hcont' : ContinuousOn fi (f '' I) := by
    have := hI; have := hI'
    let e : I ≃o f '' I := hmono.orderIso f I
    rw [continuousOn_iff_continuous_domRestrict]
    have : (f '' I).domRestrict fi = fun y => ((e.symm y : I) : ℝ) := by
      funext y
      have h1 : f ((e.symm y : I) : ℝ) = (y : ℝ) := congrArg Subtype.val (e.apply_symm_apply y)
      apply hmono.injOn (hmaps' y.2) (e.symm y).2
      rw [h1]
      exact hright y.2
    rw [this]
    exact continuous_subtype_val.comp e.symm.continuous
  -- derivative of the inverse
  have hderiv : ∀ y ∈ f '' I, HasDerivWithinAt fi (derivWithin f I (fi y))⁻¹ (f '' I) y := by
    intro y hy
    have hx : fi y ∈ I := hmaps' hy
    have hd : HasDerivWithinAt f (derivWithin f I (fi y)) I (fi y) :=
      ((hf.differentiableOn (by exact_mod_cast (by omega : m ≠ 0))) _ hx).hasDerivWithinAt
    have hne : derivWithin f I (fi y) ≠ 0 := (hpos _ hx).ne'
    have hF : HasFDerivWithinAt f (ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (derivWithin f I (fi y)) hne) : ℝ →L[ℝ] ℝ) I (fi y) := hd
    have ht : Tendsto fi (𝓝[f '' I] y) (𝓝[I] (fi y)) :=
      (hcont' y hy).tendsto_nhdsWithin hmaps'
    have hfg : ∀ᶠ z in 𝓝[f '' I] y, f (fi z) = z :=
      eventually_mem_nhdsWithin.mono fun z hz => hright hz
    exact hF.of_local_left_inverse ht hy hfg
  have hU' : UniqueDiffOn ℝ (f '' I) := by
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    refine IsIncrDiffeoOn.uniqueDiffOn_of_nontrivial hI'
      ⟨f a, mem_image_of_mem f ha, f b, mem_image_of_mem f hb, fun he => hab ?_⟩
    exact hmono.injOn ha hb he
  have hdereq : EqOn (derivWithin fi (f '' I)) (fun y => (derivWithin f I (fi y))⁻¹) (f '' I) :=
    fun y hy => (hderiv y hy).derivWithin (hU' y hy)
  have hdiff' : DifferentiableOn ℝ fi (f '' I) :=
    fun y hy => (hderiv y hy).differentiableWithinAt
  -- `f'` is `C^{m-1}` on `I`
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hf' : ContDiffOn ℝ j (derivWithin f I) I := hf.derivWithin hU (by simp)
  have key : ∀ n : ℕ, n ≤ j + 1 → ContDiffOn ℝ n fi (f '' I) := by
    intro n
    induction n with
    | zero => intro _; simpa using hcont'
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      have hcomp : ContDiffOn ℝ n (fun y => derivWithin f I (fi y)) (f '' I) :=
        (hf'.of_le (by exact_mod_cast (by omega : n ≤ j))).comp ihn hmaps'
      have hinv : ContDiffOn ℝ n (fun y => (derivWithin f I (fi y))⁻¹) (f '' I) :=
        hcomp.inv (fun y hy => (hpos _ (hmaps' hy)).ne')
      have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
      rw [this, contDiffOn_succ_iff_derivWithin hU']
      refine ⟨hdiff', by simp, hinv.congr hdereq⟩
  exact
    { ordConnected := hI
      ordConnected' := hI'
      nontrivial := hnt
      mapsTo := fun x hx => mem_image_of_mem f hx
      mapsTo_inv := hmaps'
      leftInvOn := hleft
      rightInvOn := hright
      contDiffOn := hf
      contDiffOn_inv := key (j + 1) le_rfl
      strictMonoOn := hmono }

end Model2
end CriticalCollapse
