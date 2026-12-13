module

public import CriticalCollapse.Proofs.Cxo269.AreaDatum
public import CriticalCollapse.Proofs.Mga268.ConeRadius

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CextO

/-- Graph nodes H4-AREA and C3-D1, conditional Holder export
: the actual
source cone's C4 positive radius chart and H4-GLUE's C3/third-Holder
outputs yield the concrete area datum. Positive endpoint radius, exact
image and a positive uniform slope cap are proved internally. All
constants are specific to epsilon, as the node permits. -/
theorem h4Area_forwardDatum_of_glue_inputs {n : ℕ} {V0 ε : ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hHol : ∃ K : ℝ, ∀ x ∈ forwardConeInterval n V0 ε,
      ∀ y ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) x-
        iteratedDerivWithin 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) y| ≤
        K*|x-y|^forwardHolderExponent n) :
    ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) ∧
    ∃ C : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε),
      ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
      |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) x-
        iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) y| ≤
        C*|x-y|^forwardHolderExponent n := by
  have hab := Mga268.mgApp_cone_endpoints (n := n) hε hV0
  have hI : UniqueDiffOn ℝ (forwardConeInterval n V0 ε) := uniqueDiffOn_Icc hab
  have hc : ContinuousOn
      (derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε))
      (forwardConeInterval n V0 ε) := (hr.derivWithin hI (m := 3) (by norm_num)).continuousOn
  have hne : (forwardConeInterval n V0 ε).Nonempty := ⟨V0,hab.le,le_rfl⟩
  obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  exact Cxo269.h4Area_forwardDatum_of_cone_inputs
    (Mga268.mgApp_forwardRadius_pos hε hV0 hr.continuousOn hcentre hderiv)
    hr hφ (hderiv p hp) (fun V hV => hmin hV)
    (Mga268.mgApp_radius_image hε hV0 hr.continuousOn hcentre hderiv) hHol

end CriticalCollapse.Upg277
