module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Gt36

open Set Filter Topology

/-- Graph node GT-36, one-sided inverse bootstrap: a continuous inverse on the image of a unique-differentiable
set inherits every finite order of the forward map when its within-domain
differential is invertible. No open-set extension at boundary points is used. -/
theorem gt36_inverse_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} {f : E → F} {g : F → E} {m : ℕ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ (m + 1 : ℕ) f D)
    (e : E → E ≃L[ℝ] F)
    (he : ∀ x ∈ D, HasFDerivWithinAt f (e x : E →L[ℝ] F) D x)
    (hg : ContinuousOn g (f '' D)) (hmap : MapsTo g (f '' D) D)
    (hright : RightInvOn g f (f '' D)) : ContDiffOn ℝ (m + 1 : ℕ) g (f '' D) := by
  let T := f '' D
  have hT : UniqueDiffOn ℝ T := hD.image he (fun x _ => (e x).surjective.denseRange)
  have hdg : ∀ y ∈ T, HasFDerivWithinAt g ((e (g y)).symm : F →L[ℝ] E) T y := by
    intro y hy
    exact HasFDerivWithinAt.of_local_left_inverse
      ((hg y hy).tendsto_nhdsWithin hmap) (he (g y) (hmap hy)) hy
      (eventually_mem_nhdsWithin.mono fun z hz => hright hz)
  have hdereq : EqOn (fderivWithin ℝ g T)
      (fun y => ContinuousLinearMap.inverse (fderivWithin ℝ f D (g y))) T := by
    intro y hy
    change fderivWithin ℝ g T y = ContinuousLinearMap.inverse (fderivWithin ℝ f D (g y))
    rw [(hdg y hy).fderivWithin (hT y hy),
      (he (g y) (hmap hy)).fderivWithin (hD _ (hmap hy)),
      ContinuousLinearMap.inverse_equiv]
  have hf' : ContDiffOn ℝ m (fderivWithin ℝ f D) D :=
    hf.fderivWithin hD (by norm_cast)
  have boot : ∀ n : ℕ, n ≤ m + 1 → ContDiffOn ℝ n g T := by
    intro n
    induction n with
    | zero => intro _; simpa using hg
    | succ n ih =>
      intro hn
      have hgₙ := ih (by omega)
      have hcomp : ContDiffOn ℝ n (fun y => fderivWithin ℝ f D (g y)) T :=
        (hf'.of_le (by exact_mod_cast (show n ≤ m by omega))).comp hgₙ hmap
      have hinv : ContDiffOn ℝ n
          (fun y => ContinuousLinearMap.inverse (fderivWithin ℝ f D (g y))) T := by
        intro y hy
        have hi : ContDiffAt ℝ n ContinuousLinearMap.inverse (fderivWithin ℝ f D (g y)) := by
          rw [(he (g y) (hmap hy)).fderivWithin (hD _ (hmap hy))]
          exact contDiffAt_map_inverse (e (g y))
        simpa only [Function.comp_def] using hi.comp_contDiffWithinAt y (hcomp y hy)
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_fderivWithin hT]
      exact ⟨fun y hy => (hdg y hy).differentiableWithinAt, by simp, hinv.congr hdereq⟩
  exact boot (m + 1) le_rfl

/-- Graph node GT-36, compact chart topology:
on a compact piece an injective continuous forward map has a continuous
set-theoretic inverse on its image, including the boundary. -/
theorem gt36_continuousOn_invFunOn {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [T2Space F] [Nonempty E] {D : Set E} {f : E → F}
    (hD : IsCompact D) (hf : ContinuousOn f D) (hinj : InjOn f D) :
    ContinuousOn (Function.invFunOn f D) (f '' D) := by
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let ff : D → f '' D := fun x => ⟨f x, mem_image_of_mem f x.property⟩
  have hff : Continuous ff := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp hf
  have hsurj : Function.Surjective ff := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hquot := Topology.IsQuotientMap.of_surjective_continuous hsurj hff
  rw [continuousOn_iff_continuous_domRestrict]
  apply hquot.continuous_iff.mpr
  have heq : (f '' D).domRestrict (Function.invFunOn f D) ∘ ff =
      (Subtype.val : D → E) := by
    funext x
    exact hinj.leftInvOn_invFunOn x.property
  rw [heq]
  exact continuous_subtype_val

end CriticalCollapse.Gt36
