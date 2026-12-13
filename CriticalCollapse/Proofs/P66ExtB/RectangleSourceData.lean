module

public import CriticalCollapse.Proofs.P66ExtB.CommonData
public import CriticalCollapse.Proofs.LocRi191.EdgeData
public import CriticalCollapse.Proofs.C3xCont212.RectangleData

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-APP, qualitative data registration (P66-BOOTSTRAP
L169-185): the attained outgoing datum and the actual closed negative
strip define compatible classical rectangle data. Ray V and positivity
are properties of that prescribed datum, not an exterior solution. -/
theorem rectangleData_of_source {a b lo W Λ : ℝ}
    (hab : a < b) (hlo : lo < 0) (hW : 0 < W)
    {Ω r φ : ℝ × ℝ → ℝ} {dφ dω dr : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Icc lo 0) Ω r φ)
    (hr : ∀ u ∈ Icc a b, 0 < r (u,0))
    (hφ : ContDiffOn ℝ 3 dφ (Icc 0 W))
    (hω : ContDiffOn ℝ 3 dω (Icc 0 W))
    (hR : ContDiffOn ℝ 4 dr (Icc 0 W))
    (hRay : ∀ w ∈ Icc 0 W,
      iteratedDerivWithin 2 dr (Icc 0 W) w =
        derivWithin dω (Icc 0 W) w*derivWithin dr (Icc 0 W) w-
          dr w*(derivWithin dφ (Icc 0 W) w)^2)
    (hRpos : ∀ w ∈ Icc 0 W, 0 < dr w)
    (hCorner : φ (b,0) = dφ 0 ∧ Real.log (Ω (b,0)) = dω 0 ∧ r (b,0) = dr 0) :
    C3xCont212.RectangleData 3 a b 0 W
      (fun u => (r (u,0),Real.log (Ω (u,0)),φ (u,0)))
      (fun w => (dr w,dω w,dφ w)) := by
  have hReverse : IsDoubleNullSolution 3 Λ (uIcc b a ×ˢ uIcc 0 lo) Ω r φ := by
    simpa only [uIcc_of_ge hab.le,uIcc_of_ge hlo.le] using hs
  have he := LocRi191.gt23_rectangle_edgeData hab.ne' hlo.ne' hReverse
  simp only [uIcc_of_ge hab.le,uIcc_of_ge hlo.le] at he
  refine ⟨hab,hW,by norm_num,he.1,?_,he.2.2.1,hR,he.2.2.2.2.1,?_,?_,hr,hRpos⟩
  · exact (hR.of_le (by norm_num)).prodMk (hω.prodMk hφ)
  · intro w hw
    change iteratedDerivWithin 2 dr (Icc 0 W) w-
      derivWithin dω (Icc 0 W) w*derivWithin dr (Icc 0 W) w+
      dr w*(derivWithin dφ (Icc 0 W) w)^2 = 0
    rw [hRay w hw]
    ring
  · exact Prod.ext hCorner.2.2 (Prod.ext hCorner.2.1 hCorner.1)

/-- Graph node P66-APP (P66-CLOSE section 3 T-r and section 4 C1):
positive initial radius and a nonnegative within derivative imply a
positive outgoing radius on the full natural interval. -/
theorem outgoingRadius_pos {W : ℝ} (hW : 0 < W) {r : ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r (Icc 0 W)) (hzero : 0 < r 0)
    (hd : ∀ w ∈ Icc 0 W, 0 ≤ derivWithin r (Icc 0 W) w) :
    ∀ w ∈ Icc 0 W, 0 < r w := by
  have hm : MonotoneOn r (Icc 0 W) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hr.continuousOn
      (fun w hw => ((hr.differentiableOn one_ne_zero w (interior_subset hw)).hasDerivWithinAt).mono
        interior_subset)
      (fun w hw => hd w (interior_subset hw))
  intro w hw
  exact hzero.trans_le (hm ⟨le_rfl,hW.le⟩ hw hw.1)

end CriticalCollapse.P66ExtB
