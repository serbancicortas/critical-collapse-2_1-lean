module

public import CriticalCollapse.Proofs.RiiEps.StripSourceApproximateWeights
public import CriticalCollapse.Proofs.RiiEps.StripBootstrapRechart
public import CriticalCollapse.Proofs.RiiEps.StripDispersionLogBounds

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Elem NCData GammaCe Rrx294 RrChainA RrChainC Gt36

/-- Graph node RIIE2-M (L.2675–2677, L.2686–2689): on the actual
source strip, transport the lapse and radius log bounds from the
printed dispersion rows in V to the renormalized chart using the
landed approximate comparisons. The dispersion majorant precedes
the uniform cone cutoff. This is the local dispersion transfer. -/
theorem strip_source_log_bounds_from_dispersion (n : ℕ) (hn : 4 ≤ n)
    (L eta A : ℝ) (hL : L < 0) (heta : eta < 2-alphaC (b0c n)) :
    ∃ U0 > 0, U0 ≤ 1 ∧
    ∀ uIn ∈ Ico (-U0) 0, ∀ eps V0 : ℝ, 0 < eps → eps ≤ 1/16 →
    uIn ≤ sourceConeCutoff eps → 0 ≤ V0 →
    ∀ (D : NonCollapsingInteriorData (sourceConeCutoff eps) eps L)
      (E : NonCollapsingExteriorData D (epsilonSeam (b0c n) L eps)
        (epsilonVSeam n (b0c n) L eps) V0),
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 L S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog (b0c n)) D.OmegaSq D.radius D.phi →
    (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
      E.radius (sourceConeCutoff eps,V) = D.radius (Eiib299.chartW n (sourceConeCutoff eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
      E.OmegaSq (sourceConeCutoff eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (sourceConeCutoff eps,V))) →
    let uEnd := sourceConeCutoff eps
    let VEnd := sourceStripEndpoint n L eps
    let gammaB := fun V => E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V)
    let w := sourceRenormalizedCoordinate n eps gammaB
    let J := fun V => (2*|uEnd|^((b0c n)^2)/gammaB V)^(eps*(2-eps))
    let Q := strip uIn uEnd VEnd
    let P := strip uIn uEnd (w VEnd)
    ∀ O r Onew rnew : ℝ × ℝ → ℝ,
    DifferentiableOn ℝ r Q → DifferentiableOn ℝ rnew P →
    (∀ V ∈ Icc VEnd 0, r (uEnd,V) = E.radius (uEnd,V)) →
    (∀ V ∈ Icc VEnd 0, O (uEnd,V) = E.OmegaEpsSq (uEnd,V)) →
    (∀ p ∈ Q, rnew (p.1,w p.2) = r p) →
    (∀ p ∈ Q, Onew (p.1,w p.2) = O p/J p.2) →
    let a := ((1-eps)*b0c n)^2
    let m := (2*(n : ℝ)-1)*(1-eps)^2
    let g := bondiGamma Q O r
    let R := partialV Q r
    (∀ p ∈ Q, let d := |p.1|^(a+2)+|p.2|^m
      |(|p.1|^a/g p)-(|p.1|^a/gammaApprox L a uEnd g p)| ≤ A*d*|p.1|^(2-alphaC (b0c n)-eta) ∧
      |R p-radiusVApprox L a uEnd g R p| ≤ A*d*|p.1|^(2-alphaC (b0c n)-eta)) →
    let gnew := bondiGamma P Onew rnew
    let Rnew := partialV P rnew
    ∀ p ∈ P,
      |Real.log (gnew p/gammaApprox L a uEnd gnew p)| ≤ (1/2 : ℝ) ∧
      |Real.log (Rnew p/radiusVApprox L a uEnd gnew Rnew p)| ≤ (1/2 : ℝ) := by
  obtain ⟨UB,hUB,B,hB,hRR⟩ := rr651_sourceComparisons n hn L hL
  let t := 2-alphaC (b0c n)-eta
  obtain ⟨UL,hUL,hUL1,hlog⟩ :=
    strip_log_bounds_from_dispersion A (max 1 B) t (le_max_left _ _)
      (sub_pos.mpr heta)
  let U0 := min UB UL
  refine ⟨U0,lt_min hUB hUL,(min_le_right _ _).trans hUL1,?_⟩
  intro uIn huIn eps V0 he he16 huEnd hV0 D E S hsol hcenter hradius hlapse
    uEnd VEnd gammaB w J Q P O r Onew rnew hr hrnew hrtrace hOtrace hrpull hOpull
    a m g R hdisp gnew Rnew p hp
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1,huIn.2⟩
  have hc : (b0c n)^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    rw [b0Par_c_sq n hn]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hEnd : epsilonVSeam n (b0c n) L eps = VEnd := by
    simp only [VEnd,epsilonVSeam,epsilonSeam,Eps290.vCurveEps_eq_vCurve,
      NCData.cEps,sourceStripEndpoint,sourceConeCutoff,uEps]
  have hVE : VEnd < 0 := by
    rw [← hEnd]
    exact (rrP_actualVSeamUnit D E he).1
  let I := Icc VEnd 0
  have hto (V : ℝ) (hV : V ∈ I) : V ∈ Icc (epsilonVSeam n (b0c n) L eps) V0 :=
    ⟨by simpa only [hEnd] using hV.1,hV.2.trans hV0⟩
  have hw0 : w 0 = 0 := by simp [w,sourceRenormalizedCoordinate]
  obtain ⟨hmono,_⟩ := renormalizedCoordinate_strictMono (a := (b0c n)^2) E
    (by simpa only [hEnd] using hVE.le) hV0
  have hwmono : StrictMonoOn w I := fun V hV z hz hlt =>
    hmono (hto V hV) (hto z hz) hlt
  have hdw (V : ℝ) (hV : V ∈ I) : HasDerivWithinAt w (J V) I V := by
    have hh := (renormalizedCoordinate (a := (b0c n)^2) E
      (by simpa only [hEnd] using hVE.le) hV0 (hto V hV)).2.2.2.2
    exact hh.mono (fun z hz => hto z hz)
  have hcont : ContinuousOn w I := fun V hV => (hdw V hV).continuousWithinAt
  have himage : w '' I = Icc (w VEnd) 0 := by
    rw [← hw0]
    exact hcont.image_Icc_of_monotoneOn hVE.le hwmono.monotoneOn
  have hpI : p.2 ∈ Icc (w VEnd) 0 := hp.2
  obtain ⟨V,hV,hVp⟩ : p.2 ∈ w '' I := by rwa [himage]
  have hmap : MapsTo w I (Icc (w VEnd) 0) := fun z hz =>
    himage ▸ mem_image_of_mem w hz
  have hpOld : (p.1,V) ∈ Q := ⟨hp.1,hV⟩
  have huNeg : uEnd < 0 := uEps_neg he
  have hpNeg : p.1 < 0 := hp.1.2.trans_lt huNeg
  have hU : 0 < |p.1| := abs_pos.mpr hpNeg.ne
  have hpU : |p.1| ≤ UL := by
    rw [abs_of_neg hpNeg]
    linarith only [hp.1.1,huIn.1, show U0 ≤ UL from min_le_right _ _]
  let gEnd := fun z => E.OmegaEpsSq (uEnd,z)/partialV E.domainEps E.radiusEps (uEnd,z)
  let rvEnd := fun z => partialV E.domain E.radius (uEnd,z)
  have htrace : O (uEnd,V) = gEnd V * rvEnd V / 1 := by
    rw [hOtrace V hV]
    dsimp only [gEnd,rvEnd]
    rw [E.dRadius_eq (hto V hV), div_mul_cancel₀ _ (E.dRadius_pos V (hto V hV)).ne',div_one]
  obtain ⟨hga,hra⟩ := strip_approximate_rechart (a := a) (L := L) (w := id) (D := Q)
    hVE hV (hasDerivAt_id V).hasDerivWithinAt (by norm_num)
    (fun z hz => ⟨⟨huEnd,le_rfl⟩,hz⟩) (fun z hz => E.cone z (hto z hz)) hr
    (E.solution.2.2.2.1.differentiableOn (by norm_num)) hrtrace htrace
    (E.dRadius_pos V (hto V hV)) hpNeg
  change gammaApprox L a uEnd g (p.1,V) = stripGammaA L a uEnd gEnd (p.1,V) at hga
  simp only [id_eq,div_one] at hra
  change radiusVApprox L a uEnd g R (p.1,V) = stripDvRA L a uEnd gEnd rvEnd (p.1,V) at hra
  have hOldStrip : (p.1,V) ∈ strip2 uIn (uEps eps) (epsilonVSeam n (b0c n) L eps) :=
    ⟨hp.1.1,hp.1.2,by simpa only [hEnd] using hV.1,hV.2⟩
  have hweights := (hRR (b0c n) eps uIn V0 hc he he16 huB huEnd hV0
    D E hsol hcenter hradius hlapse).2.2 (p.1,V) hOldStrip
  let d := |p.1|^(a+2)+|V|^m
  have hd : 0 < d :=
    (Real.rpow_pos_of_pos hU _).trans_le (le_add_of_nonneg_right (by positivity))
  have hB' : d/max 1 B ≤ B⁻¹*d := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hd.le hB (le_max_right _ _)
  have hdispV := hdisp (p.1,V) hpOld
  have hLogV := hlog |p.1| d (g (p.1,V)) (gammaApprox L a uEnd g (p.1,V))
    (R (p.1,V)) (radiusVApprox L a uEnd g R (p.1,V)) (|p.1|^a)
    hU hpU hd (Real.rpow_pos_of_pos hU _)
    (by rw [hga]; exact hB'.trans hweights.1)
    (by rw [hra]; exact hB'.trans hweights.2.2.1)
    hdispV.1 hdispV.2
  have hJ : 0 < J V := by
    dsimp only [J,gammaB]
    exact Real.rpow_pos_of_pos (div_pos (by positivity [abs_pos.mpr huNeg.ne])
      (div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V (hto V hV)))
        (E.dRadius_pos V (hto V hV)))) _
  have hchange := strip_bootstrap_rechart (L := L) (a := a) hVE hV hp.1
    hmap (hdw V hV) hJ hr hrnew hrpull (fun s hs => hOpull (s,V) ⟨hs,hV⟩)
  have hpoint : (p.1,w V) = p := Prod.ext rfl hVp
  dsimp only at hchange
  rw [hpoint] at hchange
  change |Real.log (gnew p/gammaApprox L a uEnd gnew p)| ≤ (1/2 : ℝ) ∧
    |Real.log (Rnew p/radiusVApprox L a uEnd gnew Rnew p)| ≤ (1/2 : ℝ)
  rw [show Real.log (gnew p/gammaApprox L a uEnd gnew p) = _ from hchange.1,
    show Real.log (Rnew p/radiusVApprox L a uEnd gnew Rnew p) = _ from hchange.2]
  exact hLogV

end CriticalCollapse.RiiEps
