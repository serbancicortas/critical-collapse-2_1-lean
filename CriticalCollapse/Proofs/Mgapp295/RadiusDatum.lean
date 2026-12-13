module

public import CriticalCollapse.Proofs.Mga268.ConeRadius
public import CriticalCollapse.Proofs.Cxo269.AreaInverse

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set CextO

/-- Graph node MG-APP-DATA#radius-map-data, V-chart analytic component
: the source positive C4 radius chart has the exact
closed radius image and a C4 inverse; the actual amplitude-scaled datum
is C3 on that image, including the centre and V=0. All derivatives and
regularity statements are within the source intervals. -/
theorem mgAppData_radiusChart {n : ℕ} {V0 ε : ℝ} {rbg φbg : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε,-|Elem.uEps ε|^(1/(2*(n:ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (fun V => φbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε)) :
    StrictMonoOn (fun V => rbg (Elem.uEps ε,V)) (forwardConeInterval n V0 ε) ∧
    (fun V => rbg (Elem.uEps ε,V)) '' forwardConeInterval n V0 ε =
      Icc 0 (forwardRadius rbg V0 ε) ∧
    ContDiffOn ℝ 4 (forwardAreaInverse n rbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) ∧
    (∀ V ∈ forwardConeInterval n V0 ε,
      forwardAreaInverse n rbg V0 ε (rbg (Elem.uEps ε,V)) = V) ∧
    ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε) (Icc 0 (forwardRadius rbg V0 ε)) := by
  have hab := Mga268.mgApp_cone_endpoints (n := n) hε hV0
  have hI : UniqueDiffOn ℝ (forwardConeInterval n V0 ε) := uniqueDiffOn_Icc hab
  have hc : ContinuousOn
      (derivWithin (fun W => rbg (Elem.uEps ε,W)) (forwardConeInterval n V0 ε))
      (forwardConeInterval n V0 ε) := (hr.derivWithin hI (m := 3) (by norm_num)).continuousOn
  have hne : (forwardConeInterval n V0 ε).Nonempty := ⟨V0,hab.le,le_rfl⟩
  obtain ⟨p,hp,hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  have hi := Mga268.mgApp_radius_image hε hV0 hr.continuousOn hcentre hderiv
  have hinv := Cxo269.h4Area_forwardAreaInverse hr (hderiv p hp) (fun V hV => hmin hV)
  have hinvC : ContDiffOn ℝ 4 (forwardAreaInverse n rbg V0 ε)
      (Icc 0 (forwardRadius rbg V0 ε)) := by simpa only [hi] using hinv.1
  have hmaps : MapsTo (forwardAreaInverse n rbg V0 ε)
      (Icc 0 (forwardRadius rbg V0 ε)) (forwardConeInterval n V0 ε) := by
    rw [← hi]
    exact (surjOn_image _ _).mapsTo_invFunOn
  refine ⟨Mga268.mgApp_radius_strictMono hr.continuousOn hderiv,hi,hinvC,hinv.2,?_⟩
  exact contDiffOn_const.mul (hφ.comp (hinvC.of_le (by norm_num)) hmaps)

end CriticalCollapse.Mgapp295
