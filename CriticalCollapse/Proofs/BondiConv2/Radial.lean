module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

namespace CriticalCollapse.BondiConv2

open Set

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.955): the first radial
chain rule at a point of a source interval, with derivatives within `I` and `J`. -/
theorem radialFirst {f r : ℝ → ℝ} {I J : Set ℝ} {v : ℝ}
    (hf : DifferentiableWithinAt ℝ f J (r v))
    (hr : DifferentiableWithinAt ℝ r I v) (hmap : MapsTo r I J)
    (hv : derivWithin r I v ≠ 0) :
    derivWithin f J (r v) = derivWithin (f ∘ r) I v / derivWithin r I v := by
  rw [derivWithin_comp v hf hr hmap]
  exact (mul_div_cancel_right₀ _ hv).symm

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.956): the second radial
identity, with pointwise C2 regularity within the source and radial intervals. -/
theorem radialSecond {f r : ℝ → ℝ} {I J : Set ℝ} {v : ℝ}
    (hf : ContDiffWithinAt ℝ 2 f J (r v)) (hr : ContDiffWithinAt ℝ 2 r I v)
    (hJ : UniqueDiffOn ℝ J) (hI : UniqueDiffOn ℝ I)
    (hpoint : v ∈ I) (hmap : MapsTo r I J) (hv : derivWithin r I v ≠ 0) :
    iteratedDerivWithin 2 f J (r v) =
      iteratedDerivWithin 2 (f ∘ r) I v / derivWithin r I v ^ 2 -
        iteratedDerivWithin 2 r I v * derivWithin (f ∘ r) I v /
          derivWithin r I v ^ 3 := by
  have hcomp := iteratedDerivWithin_comp_two hf hr hJ hI hpoint hmap
  have hfirst := derivWithin_comp v (hf.differentiableWithinAt (by norm_num))
    (hr.differentiableWithinAt (by norm_num)) hmap
  rw [hcomp, hfirst]
  field_simp
  ring

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.957): the third radial
identity, with all three derivatives within the original source intervals. -/
theorem radialThird {f r : ℝ → ℝ} {I J : Set ℝ} {v : ℝ}
    (hf : ContDiffWithinAt ℝ 3 f J (r v)) (hr : ContDiffWithinAt ℝ 3 r I v)
    (hJ : UniqueDiffOn ℝ J) (hI : UniqueDiffOn ℝ I)
    (hpoint : v ∈ I) (hmap : MapsTo r I J) (hv : derivWithin r I v ≠ 0) :
    iteratedDerivWithin 3 f J (r v) =
      iteratedDerivWithin 3 (f ∘ r) I v / derivWithin r I v ^ 3 -
      3 * iteratedDerivWithin 2 r I v * iteratedDerivWithin 2 (f ∘ r) I v /
        derivWithin r I v ^ 4 -
      iteratedDerivWithin 3 r I v * derivWithin (f ∘ r) I v /
        derivWithin r I v ^ 4 +
      3 * iteratedDerivWithin 2 r I v ^ 2 * derivWithin (f ∘ r) I v /
        derivWithin r I v ^ 5 := by
  have hcomp := iteratedDerivWithin_comp_three hf hr hJ hI hpoint hmap
  have hcomp2 := iteratedDerivWithin_comp_two (hf.of_le (by norm_num))
    (hr.of_le (by norm_num)) hJ hI hpoint hmap
  have hfirst := derivWithin_comp v (hf.differentiableWithinAt (by norm_num))
    (hr.differentiableWithinAt (by norm_num)) hmap
  rw [hfirst, hcomp2, hcomp]
  field_simp
  ring

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.952–958): all three radial
conversion identities at the chart point `(u,r(u,v))`. `I` is the fixed-u
source interval and `J` its radial domain; unique derivatives are domain typing.
Regularity is C3 on these domains, with no extension outside them. -/
theorem bondiRadialConversions (F r : ℝ × ℝ → ℝ) (u v : ℝ) (I J : Set ℝ)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J) (hpoint : v ∈ I)
    (hmap : MapsTo (fun w => r (u, w)) I J)
    (hF : ContDiffOn ℝ 3 (fun ρ => F (u, ρ)) J)
    (hr : ContDiffOn ℝ 3 (fun w => r (u, w)) I)
    (hv : derivWithin (fun w => r (u, w)) I v ≠ 0) :
    let f := fun ρ => F (u, ρ)
    let R := fun w => r (u, w)
    let g := fun w => F (u, r (u, w))
    derivWithin f J (r (u, v)) = derivWithin g I v / derivWithin R I v ∧
    iteratedDerivWithin 2 f J (r (u, v)) =
      iteratedDerivWithin 2 g I v / derivWithin R I v ^ 2 -
        iteratedDerivWithin 2 R I v * derivWithin g I v / derivWithin R I v ^ 3 ∧
    iteratedDerivWithin 3 f J (r (u, v)) =
      iteratedDerivWithin 3 g I v / derivWithin R I v ^ 3 -
      3 * iteratedDerivWithin 2 R I v * iteratedDerivWithin 2 g I v /
        derivWithin R I v ^ 4 -
      iteratedDerivWithin 3 R I v * derivWithin g I v / derivWithin R I v ^ 4 +
      3 * iteratedDerivWithin 2 R I v ^ 2 * derivWithin g I v /
        derivWithin R I v ^ 5 := by
  have hf := hF (r (u, v)) (hmap hpoint)
  have hrv := hr v hpoint
  exact ⟨radialFirst (hf.differentiableWithinAt (by norm_num))
    (hrv.differentiableWithinAt (by norm_num)) hmap hv,
    radialSecond (hf.of_le (by norm_num)) (hrv.of_le (by norm_num)) hJ hI hpoint hmap hv,
    radialThird hf hrv hJ hI hpoint hmap hv⟩

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.955–957), domain typing:
nonzero source derivative forces both closed coordinate intervals to be
nondegenerate. Thus interval uniqueness need not be an extra hypothesis. -/
theorem intervalUniqueDiff_of_nonzero {r : ℝ → ℝ} {a b c d v : ℝ}
    (hp : v ∈ Icc a b) (hmap : MapsTo r (Icc a b) (Icc c d))
    (hv : derivWithin r (Icc a b) v ≠ 0) :
    UniqueDiffOn ℝ (Icc a b) ∧ UniqueDiffOn ℝ (Icc c d) := by
  have hab : a < b := by
    by_contra hn
    have hconst : EqOn r (fun _ => r v) (Icc a b) := by
      intro w hw
      have : w = v := by grind
      rw [this]
    have he := derivWithin_congr hconst (rfl : r v = r v)
    exact hv (by simpa using he)
  have hcd : c < d := by
    by_contra hn
    have hconst : EqOn r (fun _ => r v) (Icc a b) := by
      intro w hw
      have hw' := hmap hw
      have hv' := hmap hp
      grind
    have he := derivWithin_congr hconst (rfl : r v = r v)
    exact hv (by simpa using he)
  exact ⟨uniqueDiffOn_Icc hab, uniqueDiffOn_Icc hcd⟩

/-- Graph node P:bondi-conversion-formulas (arXiv v1 L.952–958): the three radial
identities on fixed-u closed source intervals. Only interval membership,
the chart map, domain C3 regularity and nonzero d_v r are supplied; uniqueness
of derivatives and interval nondegeneracy are proved from these inputs. -/
theorem bondiRadialConversionsIcc (F r : ℝ × ℝ → ℝ) (u v a b c d : ℝ)
    (hp : v ∈ Icc a b)
    (hmap : MapsTo (fun w => r (u, w)) (Icc a b) (Icc c d))
    (hF : ContDiffOn ℝ 3 (fun ρ => F (u, ρ)) (Icc c d))
    (hr : ContDiffOn ℝ 3 (fun w => r (u, w)) (Icc a b))
    (hv : derivWithin (fun w => r (u, w)) (Icc a b) v ≠ 0) :
    let I := Icc a b
    let J := Icc c d
    let f := fun ρ => F (u, ρ)
    let R := fun w => r (u, w)
    let g := fun w => F (u, r (u, w))
    derivWithin f J (r (u, v)) = derivWithin g I v / derivWithin R I v ∧
    iteratedDerivWithin 2 f J (r (u, v)) =
      iteratedDerivWithin 2 g I v / derivWithin R I v ^ 2 -
        iteratedDerivWithin 2 R I v * derivWithin g I v / derivWithin R I v ^ 3 ∧
    iteratedDerivWithin 3 f J (r (u, v)) =
      iteratedDerivWithin 3 g I v / derivWithin R I v ^ 3 -
      3 * iteratedDerivWithin 2 R I v * iteratedDerivWithin 2 g I v /
        derivWithin R I v ^ 4 -
      iteratedDerivWithin 3 R I v * derivWithin g I v / derivWithin R I v ^ 4 +
      3 * iteratedDerivWithin 2 R I v ^ 2 * derivWithin g I v /
        derivWithin R I v ^ 5 := by
  obtain ⟨hI, hJ⟩ := intervalUniqueDiff_of_nonzero hp hmap hv
  exact bondiRadialConversions F r u v _ _ hI hJ hp hmap hF hr hv

end CriticalCollapse.BondiConv2
