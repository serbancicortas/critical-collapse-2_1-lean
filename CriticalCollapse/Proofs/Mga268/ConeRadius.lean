module

public import CriticalCollapse.Proofs.CextO.Forward
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section

namespace CriticalCollapse.Mga268

open Set CextO

/-- Graph node MG-APP#non-vacuity (arXiv v1 L.2361–2365):
the source cone has distinct centre and outer endpoints. The centre's common
V coordinate is `-|u_eps|^(1/(2n))`; the overlap cutoff `V_mathcalC` in the
paper is a different point. No radius-positivity premise is used. -/
theorem mgApp_cone_endpoints {n : ℕ} {V0 ε : ℝ}
    (hε : 0 < ε) (hV0 : 0 < V0) :
    -|Elem.uEps ε| ^ (1 / (2 * (n : ℝ))) < V0 := by
  have hu : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε).ne
  have hp := Real.rpow_pos_of_pos hu (1 / (2 * (n : ℝ)))
  linarith

/-- Graph node MG-APP#non-vacuity: the source
radius map is strictly increasing on its actual closed cone interval, using
only its within-interval derivative and continuity there. -/
theorem mgApp_radius_strictMono {n : ℕ} {V0 ε : ℝ} {rbg : ℝ × ℝ → ℝ}
    (hr : ContinuousOn (fun V => rbg (Elem.uEps ε, V)) (forwardConeInterval n V0 ε))
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε, W)) (forwardConeInterval n V0 ε) V) :
    StrictMonoOn (fun V => rbg (Elem.uEps ε, V)) (forwardConeInterval n V0 ε) := by
  exact Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hr hderiv

/-- Graph node MG-APP#non-vacuity: the concrete
endpoint radius `R_eps = r_bg(u_eps,V0)` is positive, since the source radius
starts at zero at the centre and has positive within-cone derivative through
the nontrivial outer endpoint. This discharges the audited positive-radius gap. -/
theorem mgApp_forwardRadius_pos {n : ℕ} {V0 ε : ℝ} {rbg : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContinuousOn (fun V => rbg (Elem.uEps ε, V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε, -|Elem.uEps ε| ^ (1 / (2 * (n : ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε, W)) (forwardConeInterval n V0 ε) V) :
    0 < forwardRadius rbg V0 ε := by
  have hab := mgApp_cone_endpoints (n := n) hε hV0
  have hm := mgApp_radius_strictMono hr hderiv
  have hlt := hm (show -|Elem.uEps ε| ^ (1 / (2 * (n : ℝ))) ∈
      forwardConeInterval n V0 ε from ⟨le_rfl, hab.le⟩)
    (show V0 ∈ forwardConeInterval n V0 ε from ⟨hab.le, le_rfl⟩) hab
  simpa only [hcentre, forwardRadius] using hlt

/-- Graph node MG-APP#non-vacuity, source-radius binding: the concrete radius map has exactly the source image `[0,R_eps]`.
The image and positive endpoint follow from the radius-map premises, rather
than being assumed for an otherwise arbitrary radius. -/
theorem mgApp_radius_image {n : ℕ} {V0 ε : ℝ} {rbg : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hV0 : 0 < V0)
    (hr : ContinuousOn (fun V => rbg (Elem.uEps ε, V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε, -|Elem.uEps ε| ^ (1 / (2 * (n : ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε, W)) (forwardConeInterval n V0 ε) V) :
    (fun V => rbg (Elem.uEps ε, V)) '' forwardConeInterval n V0 ε =
      Icc 0 (forwardRadius rbg V0 ε) := by
  have hm := mgApp_radius_strictMono hr hderiv
  have hi := hr.image_Icc_of_monotoneOn
    (mgApp_cone_endpoints (n := n) hε hV0).le hm.monotoneOn
  simpa only [hcentre, forwardConeInterval, forwardRadius] using hi

end CriticalCollapse.Mga268
