module

public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds
public import CriticalCollapse.Proofs.BnChainA.ExteriorJacobianSource
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed

@[expose] public section
namespace CriticalCollapse.FrontierGT

open Set Rrx294 MeasureTheory

/-- Graph node GT-CONT-DM6 ( and TeX L.2681–2689).
The literal renormalized integral of the background lapse/radius-slope
ratio is C4 wherever the two positive profiles are C3 and C4. Its
Jacobian is the original integrand on every nondegenerate subinterval. -/
theorem gtContDm6_tildeCoordinate {L V0 eps c a : ℝ} (hL : L < 0) (hV0 : 0 < V0)
    (ha : a < 0) {O R : ℝ → ℝ}
    (hO : ContDiffOn ℝ 3 O (Icc L V0)) (hR : ContDiffOn ℝ 4 R (Icc L V0))
    (hOp : ∀ V ∈ Icc L V0, 0 < O V)
    (hRp : ∀ V ∈ Icc L V0, 0 < derivWithin R (Icc L V0) V) :
    let J := Icc L V0
    let γ := fun V => O V/derivWithin R J V
    let j := fun V => (2*|a|^(c^2)/γ V)^(eps*(2-eps))
    let w := tildeV eps (c^2) |a| γ
    ContDiffOn ℝ 4 w J ∧
    (∀ V ∈ J, derivWithin w J V = j V ∧ 0 < j V) ∧
    ∀ lo hi : ℝ, L ≤ lo → lo < hi → hi ≤ V0 →
      ∀ V ∈ Icc lo hi, derivWithin w (Icc lo hi) V = j V := by
  intro J γ j w
  have hLV := hL.trans hV0
  have hJ := uniqueDiffOn_Icc hLV
  have hzero : (0:ℝ) ∈ J := ⟨hL.le,hV0.le⟩
  have hΓ : ContDiffOn ℝ 3 γ J :=
    hO.div (hR.derivWithin hJ (by norm_num)) (fun V hV => (hRp V hV).ne')
  have hΓp : ∀ V ∈ J, 0 < γ V := fun V hV => div_pos (hOp V hV) (hRp V hV)
  have hBase : ∀ V ∈ J, 0 < 2*|a|^(c^2)/γ V := fun V hV =>
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)) (hΓp V hV)
  have hj : ContDiffOn ℝ 3 j J :=
    (contDiffOn_const.div hΓ (fun V hV => (hΓp V hV).ne')).rpow_const_of_ne
      (fun V hV => (hBase V hV).ne')
  have hd (V : ℝ) (hV : V ∈ J) : HasDerivWithinAt w (j V) J V := by
    let : Fact (V ∈ J) := ⟨hV⟩
    apply intervalIntegral.integral_hasDerivWithinAt_right (s := J) (t := J)
    · exact (hj.continuousOn.mono (uIcc_subset_Icc hzero hV)).intervalIntegrable
    · exact hj.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc V
    · exact hj.continuousOn V hV
  have hEq : EqOn (derivWithin w J) j J := fun V hV => (hd V hV).derivWithin (hJ V hV)
  refine ⟨?_,fun V hV => ⟨hEq hV,Real.rpow_pos_of_pos (hBase V hV) _⟩,?_⟩
  · exact (contDiffOn_succ_iff_derivWithin (n := 3) hJ).mpr
      ⟨fun V hV => (hd V hV).differentiableWithinAt,by simp,hj.congr (fun V hV => hEq hV)⟩
  · intro lo hi hlo hlt hhi V hV
    have hsub : Icc lo hi ⊆ J := Icc_subset_Icc hlo hhi
    exact ((hd V (hsub hV)).mono hsub).derivWithin (uniqueDiffOn_Icc hlt V hV)

end CriticalCollapse.FrontierGT
