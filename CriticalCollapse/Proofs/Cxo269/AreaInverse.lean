module

public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.CextO.Forward

@[expose] public section
namespace CriticalCollapse.Cxo269
open Set CextO

/-- Graph node H4-AREA#radius-diffeo: a
C4 radius map with a positive lower bound for its within-interval first
derivative has a C4 inverse on its image, including both endpoints.
The inverse laws and regularity are asserted only on the source image.
No nondegeneracy premise is needed for the analytic conclusion. -/
theorem h4Area_radiusDiffeo {a b c : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc a b)) (hc : 0 < c)
    (hderiv : ∀ x ∈ Icc a b, c ≤ derivWithin f (Icc a b) x) :
    ContDiffOn ℝ 4 (Function.invFunOn f (Icc a b)) (f '' Icc a b) ∧
      LeftInvOn (Function.invFunOn f (Icc a b)) f (Icc a b) := by
  have hpos : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x :=
    fun x hx => hc.trans_le (hderiv x hx)
  have hmono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hf.continuousOn hpos
  refine ⟨?_,hmono.injOn.leftInvOn_invFunOn⟩
  by_cases hab : a < b
  · exact (Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩ hf (by norm_num) hpos).contDiffOn_inv
  · apply (contDiffOn_const : ContDiffOn ℝ 4
      (fun _ : ℝ => Function.invFunOn f (Icc a b) (f a)) (f '' Icc a b)).congr
    rintro y ⟨x,hx,rfl⟩
    have hxa : x = a := by linarith only [hx.1,hx.2,le_of_not_gt hab]
    rw [hxa]

/-- Graph node H4-AREA#radius-diffeo, actual forward-cone carriers
: the inverse
V(r) used by the actual datum is C4 on the image of the outgoing
background radius map. Its source C4 and positive-slope hypotheses are
exactly those of the radius-diffeomorphism node. -/
theorem h4Area_forwardAreaInverse {n : ℕ} {V0 ε c : ℝ}
    {rbg : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hc : 0 < c)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      c ≤ derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V) :
    ContDiffOn ℝ 4 (forwardAreaInverse n rbg V0 ε)
      ((fun V => rbg (Elem.uEps ε,V)) '' forwardConeInterval n V0 ε) ∧
    ∀ V ∈ forwardConeInterval n V0 ε,
      forwardAreaInverse n rbg V0 ε (rbg (Elem.uEps ε,V)) = V := by
  exact h4Area_radiusDiffeo hr hc hderiv

end CriticalCollapse.Cxo269
