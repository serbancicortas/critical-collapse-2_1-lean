module

public import CriticalCollapse.Proofs.RiEps.BondiCompactCubic

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter Topology DoubleNull

/-- Graph node RIE-BCU ( §4): nonzero radial
Jacobian carries each source interior point into the interior of the
actual Bondi image. This is a local inverse-function argument; no
extension of the closed source solution is assumed. -/
theorem bondiImage_interior
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r D) (hv : ∀ p ∈ D, partialV D r p ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ interior D) :
    Gt36.bondiMap r p ∈ interior (Gt36.bondiMap r '' D) := by
  let chart := Gt36.bondiMap r
  have hpD : p ∈ D := interior_subset hp
  have hnhds : D ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
  have hc : ContDiffOn ℝ 1 chart D := contDiffOn_fst.prodMk hr
  have hd := (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := D)).prodMk
    (hr.differentiableOn (by norm_num) p hpD).hasFDerivWithinAt
  change HasFDerivWithinAt chart ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (fderivWithin ℝ r D p)) D p at hd
  rw [Calc.fderivWithin_eq_partials] at hd
  let e := Gt36.bondiDifferentialEquiv (partialU D r p) (partialV D r p) (hv p hpD)
  have he : HasFDerivAt chart (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
    hd.hasFDerivAt hnhds
  have hs : HasStrictFDerivAt chart (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
    ((hc p hpD).contDiffAt hnhds).hasStrictFDerivAt' he (by norm_num)
  apply mem_interior_iff_mem_nhds.mpr
  rw [← hs.map_nhds_eq_of_equiv]
  exact Filter.mem_map.mpr (mem_of_superset hnhds (subset_preimage_image chart D))

/-- Graph node RIE-BCU ( §4): the actual
Bondi image inherits accumulation by its interior. Together with
unique within-domain differentiation this supplies the boundary
commutations needed by the cubic coordinate conversion. -/
theorem bondiImage_subset_closure_interior
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hclosure : D ⊆ closure (interior D)) (hr : ContDiffOn ℝ 1 r D)
    (hv : ∀ p ∈ D, partialV D r p ≠ 0) :
    Gt36.bondiMap r '' D ⊆ closure (interior (Gt36.bondiMap r '' D)) := by
  rintro _ ⟨p,hp,rfl⟩
  have hc : ContinuousOn (Gt36.bondiMap r) D :=
    (contDiffOn_fst.prodMk hr).continuousOn
  have hcp := (hc p hp).mono interior_subset
  apply closure_mono (s := Gt36.bondiMap r '' interior D) _
    (hcp.mem_closure_image (hclosure hp))
  rintro _ ⟨q,hq,rfl⟩
  exact bondiImage_interior hr hv hq

end CriticalCollapse.RiEps
