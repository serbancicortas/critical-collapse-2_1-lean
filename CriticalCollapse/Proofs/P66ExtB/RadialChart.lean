module

public import CriticalCollapse.Proofs.Gt36.InverseWithin
public import CriticalCollapse.Proofs.P66ExtB.Taylor

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node EXT-B3 (EXTE-CLOSE §4, legitimate Bondi chart): a C4
radius with strictly positive derivative on a nondegenerate closed slice
has a C4 inverse on its actual image interval. The chart includes both
endpoints and uses only within-domain derivatives. -/
theorem radialChart_interval {a b : ℝ} (hab : a < b) {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r (Icc a b))
    (hpos : ∀ v ∈ Icc a b, 0 < derivWithin r (Icc a b) v) :
    let I := Icc a b
    let J := Icc (r a) (r b)
    let V := Function.invFunOn r I
    r a < r b ∧ r '' I = J ∧ MapsTo V J I ∧
      LeftInvOn V r I ∧ RightInvOn V r J ∧ ContDiffOn ℝ 4 V J := by
  classical
  let I := Icc a b
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hd := hr.differentiableOn (by norm_num)
  have hmono : StrictMonoOn r I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hr.continuousOn
    intro v hv
    have hm : I ∈ nhds v := mem_interior_iff_mem_nhds.mp hv
    rw [← derivWithin_of_mem_nhds hm]
    exact hpos v (interior_subset hv)
  have hrab := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hImage : r '' I = Icc (r a) (r b) :=
    hr.continuousOn.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
  let V := Function.invFunOn r I
  have hsurj : SurjOn r I (r '' I) := surjOn_image r I
  have hmap := hsurj.mapsTo_invFunOn
  have hright := hsurj.rightInvOn_invFunOn
  let e : ℝ → ℝ ≃L[ℝ] ℝ := fun v =>
    if h : derivWithin r I v ≠ 0 then
      ContinuousLinearEquiv.equivOfInverse
        (derivWithin r I v • ContinuousLinearMap.id ℝ ℝ)
        ((derivWithin r I v)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
        (by intro x; simp [h]) (by intro x; simp [h])
    else ContinuousLinearEquiv.refl ℝ ℝ
  have he (v : ℝ) (hv : v ∈ I) :
      HasFDerivWithinAt r (e v : ℝ →L[ℝ] ℝ) I v := by
    have hn := (hpos v hv).ne'
    dsimp only [e]
    rw [dite_eq_left hn]
    have hdv : HasDerivWithinAt r (derivWithin r I v) I v := (hd v hv).hasDerivWithinAt
    change HasFDerivWithinAt r (derivWithin r I v • ContinuousLinearMap.id ℝ ℝ) I v
    convert hdv.hasFDerivWithinAt using 1
    ext
    simp [mul_comm]
  have hInv : ContDiffOn ℝ 4 V (r '' I) :=
    Gt36.gt36_inverse_contDiffOn (m := 3) hI hr e he
      (Gt36.gt36_continuousOn_invFunOn isCompact_Icc hr.continuousOn hmono.injOn)
      hmap hright
  dsimp only
  exact ⟨hrab, hImage, hImage ▸ hmap, hmono.injOn.leftInvOn_invFunOn,
    hImage ▸ hright, hImage ▸ hInv⟩

end CriticalCollapse.P66ExtB
