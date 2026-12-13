module

public import CriticalCollapse.Proofs.NonColl.NaturalUnion
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Geom

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(GT-CONT section 2.9 and BNASM-CLOSE section 6): the full old-V exterior
interval has exactly its full image under a continuous increasing outgoing
chart. The terminal endpoint is mapped to W(V0), not to a comparison cutoff. -/
theorem mainNoncollapsing_exteriorChartImage
    {uIn uEps κ V₀ : ℝ} {W : ℝ → ℝ}
    (hV : 0 ≤ V₀) (hW : ContinuousOn W (Icc 0 V₀))
    (hmono : MonotoneOn W (Icc 0 V₀)) (hzero : W 0 = 0) :
    (fun p : ℝ × ℝ => (p.1,W p.2+κ)) '' (Icc uIn uEps ×ˢ Icc 0 V₀) =
      Icc uIn uEps ×ˢ Icc κ (W V₀+κ) := by
  have himage : W '' Icc 0 V₀ = Icc 0 (W V₀) := by
    have hh := hW.image_Icc_of_monotoneOn hV hmono
    simpa only [hzero] using hh
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    have hqW : W q.2 ∈ Icc 0 (W V₀) := himage ▸ mem_image_of_mem W hq.2
    exact ⟨hq.1,by linarith [hqW.1],by linarith [hqW.2]⟩
  · intro hp
    have hpW : p.2-κ ∈ W '' Icc 0 V₀ := by
      rw [himage]
      exact ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    obtain ⟨V,hV,he⟩ := hpW
    exact ⟨(p.1,V),⟨hp.1,hV⟩,Prod.ext rfl (by dsimp; linarith)⟩

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE section 6): the four actual chart pieces, including the
nonlinear image of ALL old-V in [0,V0], cover the whole mixed domain.
Both interfaces and the old-V terminal endpoint are retained. -/
theorem mainNoncollapsing_fourRegionChartUnion
    {uIn uEps κ V₀ ξcut : ℝ} {ξCurve W : ℝ → ℝ}
    (hV : 0 ≤ V₀) (hcut : ξcut ≤ κ)
    (hcurve : ∀ u ∈ Icc uIn uEps, u ≤ ξCurve u ∧ ξCurve u ≤ ξcut)
    (hW : ContinuousOn W (Icc 0 V₀))
    (hmono : MonotoneOn W (Icc 0 V₀)) (hzero : W 0 = 0) :
    kM uIn uEps (W V₀+κ) =
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.1 ≤ p.2 ∧ p.2 ≤ ξCurve p.1} ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ ξCurve p.1 ≤ p.2 ∧ p.2 ≤ ξcut} ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ ξcut ≤ p.2 ∧ p.2 ≤ κ} ∪
      (fun p : ℝ × ℝ => (p.1,W p.2+κ)) '' (Icc uIn uEps ×ˢ Icc 0 V₀) := by
  have hWV : 0 ≤ W V₀ := by
    have hh := hmono (left_mem_Icc.mpr hV) (right_mem_Icc.mpr hV) hV
    rwa [hzero] at hh
  rw [mainNoncollapsing_exteriorChartImage hV hW hmono hzero]
  have hh := mainNoncollapsing_fourRegionUnion hWV hcut hcurve
  have himage :
      (fun p : ℝ × ℝ => (p.1,p.2+κ)) '' (Icc uIn uEps ×ˢ Icc 0 (W V₀)) =
        Icc uIn uEps ×ˢ Icc κ (W V₀+κ) := by
    simpa only [id_eq] using mainNoncollapsing_exteriorChartImage
      (uIn := uIn) (uEps := uEps) (κ := κ) (W := id) hWV continuousOn_id
      (fun _ _ _ _ h => h) rfl
  rwa [himage] at hh

end CriticalCollapse.NonColl
