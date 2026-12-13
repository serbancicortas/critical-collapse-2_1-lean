module

public import CriticalCollapse.Proofs.RrChainD.GSourceChart
public import CriticalCollapse.Proofs.Rrx294.StripPointwise
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set B0 BnChainA DoubleNull GammaCe RrChainC Rrx294

/-- STRIP2-G/J and RR-65-6 (arXiv v1 L.2745–2754). Exterior carriers
with the same background induce the same zero-normalized coordinate
and inverse on the closed physical strip. Field equality in the
physical coordinate therefore yields equality in the actual
renormalized chart, including the lapse Jacobian. -/
theorem strip2_fields_agree_in_sharedRenormalizedChart
    {uIn t eps Λ v VEnd V₀ a : ℝ} {D D' : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData D v VEnd V₀)
    (E' : NonCollapsingExteriorData D' v VEnd V₀)
    (hVEnd : VEnd < 0) (hV₀ : 0 ≤ V₀)
    (hDom : E.domain = E'.domain)
    (hΩBg : E.OmegaSq = E'.OmegaSq) (hrBg : E.radius = E'.radius)
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hPhysical : ∀ p ∈ strip2 uIn t VEnd, Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p) :
    let w := tildeV eps a |t|
      (fun x => E.OmegaSq (t,x) / partialV E.domain E.radius (t,x))
    let w' := tildeV eps a |t|
      (fun x => E'.OmegaSq (t,x) / partialV E'.domain E'.radius (t,x))
    let f := Function.invFunOn w (Icc VEnd 0)
    let f' := Function.invFunOn w' (Icc VEnd 0)
    w = w' ∧ ∀ p ∈ strip2 uIn t (w VEnd),
      Ω (p.1,f p.2) * Real.exp (-coneLogJacobian E a (f p.2)) =
        Ω' (p.1,f' p.2) * Real.exp (-coneLogJacobian E' a (f' p.2)) ∧
      r (p.1,f p.2) = r' (p.1,f' p.2) ∧
      φ (p.1,f p.2) = φ' (p.1,f' p.2) := by
  intro w w' f f'
  have hw : w = w' := by
    dsimp only [w,w']
    rw [hDom,hΩBg,hrBg]
  have hf : f = f' := by dsimp only [f,f']; rw [hw]
  have hJac (x : ℝ) : coneLogJacobian E a x = coneLogJacobian E' a x := by
    unfold coneLogJacobian
    rw [hDom,hΩBg,hrBg]
  have hChart : IsIncrDiffeoOn 4 w f (Icc VEnd 0) (Icc (w VEnd) 0) :=
    strip2G_actualChartC4 (a := a) E hVEnd hV₀
  refine ⟨hw, fun p hp => ?_⟩
  have hp' : (p.1,f p.2) ∈ strip2 uIn t VEnd := ⟨hp.1,hp.2.1,hChart.mapsTo_inv hp.2.2⟩
  obtain ⟨hΩ,hr,hφ⟩ := hPhysical _ hp'
  exact ⟨by rw [← hf,hJac,hΩ], by rw [← hf,hr], by rw [← hf,hφ]⟩


/-- STRIP2-G/J and RR-65-6 (Definition 6.1). The BNC-01 coordinate
with transition starting above the epsilon seam agrees up to that
seam with any outgoing chart using the original negative gauge.
The comparison applies even when the two transition points differ. -/
theorem strip2_commonCharts_agreeToNegativeSeam
    {n : ℕ} (hn : 1 ≤ n) {t seam b vStar : ℝ}
    (hsb : seam ≤ b) (hb : b < 0)
    (hsStar : seam ≤ vStar) (hStar : vStar < 0)
    {K : ℝ → ℝ}
    (hK : EqOn K (inverseOutgoingChart n) (Icc (b0Vchart n t) (b0Vchart n b))) :
    EqOn K (bnc01CommonCoordinate n vStar) (Icc (b0Vchart n t) (b0Vchart n seam)) := by
  intro V hV
  have hSeam : seam < 0 := hsb.trans_lt hb
  have hVneg : V < 0 := hV.2.trans_lt (b0Vchart_neg hSeam)
  have hK' := hK (show V ∈ Icc (b0Vchart n t) (b0Vchart n b) from
    ⟨hV.1,hV.2.trans ((b0Vchart_le_iff hn hSeam hb).2 hsb)⟩)
  let x := inverseOutgoingChart n V
  have hx : x < 0 := by
    dsimp only [x]
    rw [inverseOutgoingChart_eq_b0vOfV]
    exact b0vOfV_neg hVneg
  have hInv : b0Vchart n x = V := by
    dsimp only [x]
    rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hVneg]
  have hxSeam : x ≤ seam := (b0Vchart_le_iff hn hx hSeam).1 (hInv.symm ▸ hV.2)
  have hCommon : bnc01CommonCoordinate n vStar V = x := by
    rw [← hInv]
    exact bnc01_common_centre hn hStar (hxSeam.trans hsStar)
  exact hK'.trans hCommon.symm

end CriticalCollapse.RrChainD
