module

public import CriticalCollapse.Proofs.Mgp282.TimeLabels

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Filter Topology

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): a positive C²
initial-radius label map on a closed interval has a C² inverse with its
exact reciprocal derivative, including within-domain endpoint derivatives. -/
lemma radiusLabel_inverse {c d : ℝ} {f f' : ℝ → ℝ} (hcd : c < d)
    (hf : ContDiffOn ℝ 2 f (Icc c d))
    (hd : ∀ x ∈ Icc c d, HasDerivWithinAt f (f' x) (Icc c d) x)
    (hp : ∀ x ∈ Icc c d, 0 < f' x) :
    StrictMonoOn f (Icc c d) ∧
      ContDiffOn ℝ 2 (Function.invFunOn f (Icc c d)) (f '' Icc c d) ∧
      ∀ x ∈ Icc c d, HasDerivWithinAt (Function.invFunOn f (Icc c d)) (f' x)⁻¹
        (f '' Icc c d) (f x) := by
  classical
  let I := Icc c d
  let g := Function.invFunOn f I
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hcd
  have hm : StrictMonoOn f I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuousOn
    intro x hx
    have hxI : x ∈ I := interior_subset hx
    rw [(hd x hxI).hasDerivAt (mem_interior_iff_mem_nhds.mp hx) |>.deriv]
    exact hp x hxI
  have hl : LeftInvOn g f I := hm.injOn.leftInvOn_invFunOn
  have hmap : MapsTo g (f '' I) I := (surjOn_image f I).mapsTo_invFunOn
  have hr : RightInvOn g f (f '' I) := (surjOn_image f I).rightInvOn_invFunOn
  have hc : ContinuousOn g (f '' I) := Gt36P.Chart.gt36_continuousOn_invFunOn
    isCompact_Icc hf.continuousOn hm.injOn
  let e : ℝ → ℝ ≃L[ℝ] ℝ := fun x => if hx : x ∈ I then
    ContinuousLinearEquiv.equivOfInverse
      (f' x • ContinuousLinearMap.id ℝ ℝ) ((f' x)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (by intro p; simp [(hp x hx).ne']) (by intro p; simp [(hp x hx).ne'])
    else ContinuousLinearEquiv.refl ℝ ℝ
  have he : ∀ x ∈ I, HasFDerivWithinAt f (e x : ℝ →L[ℝ] ℝ) I x := by
    intro x hx
    have heq : (e x : ℝ →L[ℝ] ℝ) = (1 : ℝ →L[ℝ] ℝ).smulRight (f' x) := by
      simp only [e,hx,dite_true]
      apply ContinuousLinearMap.ext
      intro z
      simp [mul_comm]
    rw [heq]
    exact (hd x hx).hasFDerivWithinAt
  refine ⟨hm,Gt36P.Chart.gt36_inverse_contDiffOn (m := 1) hu hf e he hc hmap hr,?_⟩
  intro x hx
  have hy : f x ∈ f '' I := mem_image_of_mem _ hx
  have hdf : HasFDerivWithinAt f (e x : ℝ →L[ℝ] ℝ) I (g (f x)) := by
    rw [hl hx]
    exact he x hx
  have hdi := HasFDerivWithinAt.of_local_left_inverse
    ((hc (f x) hy).tendsto_nhdsWithin hmap) hdf hy
    (eventually_mem_nhdsWithin.mono fun y hy => hr hy)
  convert! hdi.hasDerivWithinAt using 1
  have hxI : x ∈ I := hx
  simp only [e,dite_eq_left hxI]
  change (f' x)⁻¹ = (f' x)⁻¹ * (1 : ℝ)
  rw [mul_one]

end CriticalCollapse.Mgp282
