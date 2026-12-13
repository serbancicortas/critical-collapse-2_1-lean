module

public import CriticalCollapse.Proofs.Upg277.SignedHolder
public import CriticalCollapse.Proofs.Upg277.ForwardSource

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CextO

/-- Graph nodes H4-GLUE and C3-D1, actual cone third-jet Holder clause
: once the
source one-sided fourth-derivative bound and matching C3 trace are
available, the Holder conclusion holds across zero on the entire
actual cone. At n=4 the bound is |V|^(-9/23); at n>=5 it is bounded.
This is conditional on the unlanded H4-RII/EXT and matching outputs. -/
theorem h4Glue_cone_holder_of_fourth_inputs {n : ℕ} {V0 ε : ℝ} {φbg : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hV0 : 0 < V0)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1))) :
    ∃ K : ℝ, ∀ x ∈ forwardConeInterval n V0 ε, ∀ y ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) x-
        iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) y| ≤
        K*|x-y|^forwardHolderExponent n := by
  obtain ⟨C,hC,hbound⟩ := hbound
  have ha : -|Elem.uEps ε|^(1/(2*(n:ℝ))) < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _)
  have hab := Mga268.mgApp_cone_endpoints (n := n) hε hV0
  have hI : UniqueDiffOn ℝ (forwardConeInterval n V0 ε) := uniqueDiffOn_Icc hab
  have hα : 0 < forwardHolderExponent n ∧ forwardHolderExponent n ≤ 1 := by
    unfold forwardHolderExponent
    split <;> norm_num
  exact ⟨_,h4Glue_holder_signed ha hV0 hα.1 hα.2 hC
    (hφ.continuousOn_iteratedDerivWithin (by norm_num) hI) hd hbound⟩

/-- Graph nodes H4-AREA and C3-D1: the actual
source radius chart and one-sided fourth-jet bounds imply the concrete
area-radius C3/third-Holder datum. The Holder conclusion is proved,
rather than supplied as an additional premise. All constants may
depend on epsilon, exactly as in the node. -/
theorem h4Area_forwardDatum_of_fourth_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hd : ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      HasDerivWithinAt
        (iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
        (iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t)
        (forwardConeInterval n V0 ε) t)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ forwardConeInterval n V0 ε, t ≠ 0 →
      |iteratedDerivWithin 4 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) t| ≤
        C*(1+|t|^(forwardHolderExponent n-1))) :
    ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) ∧
    ∃ K : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε), ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
      |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) x-
        iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) y| ≤
        K*|x-y|^forwardHolderExponent n := by
  exact h4Area_forwardDatum_of_glue_inputs hε hV0 hr hcentre hderiv hφ
    (h4Glue_cone_holder_of_fourth_inputs hε hV0 hφ hd hbound)

end CriticalCollapse.Upg277
