module

public import CriticalCollapse.Proofs.RiiEps.StripApproximateRechart
public import CriticalCollapse.Proofs.RiiEps.StripComparisonWeights
public import CriticalCollapse.Proofs.RiiEps.SourceWidth
public import CriticalCollapse.Proofs.RrChainA.SourceComparisons
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Elem NCData GammaCe Rrx294 RrChainA RrChainC Gt36

/-- Graph node RIIE2-M (STRIP2-CLOSE §2.3, L.2655–2657 and L.2686–2689):
the landed RR-65-1 approximate comparisons in the literal renormalized
strip. Radius and lapse match the prescribed outgoing traces by the
coordinate transformation. No bulk comparison of the actual strip
solution is used. Both endpoints of the outgoing interval are included. -/
theorem strip_source_approximate_weights (n : ℕ) (hn : 4 ≤ n) (L : ℝ) (hL : L < 0) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ C ≥ (1 : ℝ),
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
    let P := strip uIn uEnd (w VEnd)
    ∀ O r : ℝ × ℝ → ℝ, DifferentiableOn ℝ r P →
    (∀ V ∈ Icc VEnd 0, r (uEnd,w V) = E.radius (uEnd,V)) →
    (∀ V ∈ Icc VEnd 0, O (uEnd,w V) = E.OmegaEpsSq (uEnd,V)/J V) →
    ∀ p ∈ P,
      let a := 1-1/(2*(n : ℝ))
      let ae := ((1-eps)*b0c n)^2
      let d := |p.1|^(a+2)+|p.2|^(2*(n : ℝ)-1)
      let g := bondiGamma P O r
      let ga := gammaApprox L ae uEnd g
      let ra := radiusVApprox L ae uEnd g (partialV P r)
      d/C ≤ ra p ∧ ra p ≤ C*d ∧ |p.1|^a/(C*d) ≤ ga p ∧ ga p ≤ C*|p.1|^a/d := by
  obtain ⟨UB,hUB,B,hB,hbulk⟩ := rr651_sourceComparisons n hn L hL
  obtain ⟨UA,hUA,A₀,hA₀,hchart⟩ := tildeVComparability n hn L hL
  let U0 := min 1 (min UB UA)
  let A := 64*A₀
  let q := 2*(n : ℝ)-1
  let C := 4*max 1 B*A*A^q
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hC : 1 ≤ C := by
    dsimp only [C]
    have hH := Real.one_le_rpow hA hq
    calc
      (1 : ℝ) = 1*1*1*1 := by norm_num
      _ ≤ 4*max 1 B*A*A^q := by gcongr <;> norm_num
  refine ⟨U0,lt_min zero_lt_one (lt_min hUB hUA),min_le_left _ _,C,hC,?_⟩
  intro uIn huIn eps V0 he he16 huEnd hV0 D E S hsol hcenter hdR hdO
    uEnd VEnd gammaB w J P O r hr htrace hlapse p hp a ae d g ga ra
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1,huIn.2⟩
  have huA : uIn ∈ Ico (-UA) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans huIn.1,huIn.2⟩
  have hcsq : (b0c n)^2 = a := b0Par_c_sq n hn
  have hc : (b0c n)^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    rw [hcsq]
    dsimp [a]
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
  have hwmono : StrictMonoOn w I := fun V hV t ht hlt =>
    hmono (hto V hV) (hto t ht) hlt
  have hdw (V : ℝ) (hV : V ∈ I) : HasDerivWithinAt w (J V) I V := by
    have hh := (renormalizedCoordinate (a := (b0c n)^2) E
      (by simpa only [hEnd] using hVE.le) hV0 (hto V hV)).2.2.2.2
    exact hh.mono (fun t ht => hto t ht)
  have hcont : ContinuousOn w I := fun V hV => (hdw V hV).continuousWithinAt
  have himage : w '' I = Icc (w VEnd) 0 := by
    rw [← hw0]
    exact hcont.image_Icc_of_monotoneOn hVE.le hwmono.monotoneOn
  have hpI : p.2 ∈ Icc (w VEnd) 0 := hp.2
  obtain ⟨V,hV,hVp⟩ : p.2 ∈ w '' I := by rwa [himage]
  have hmap (v : ℝ) (hv : v ∈ I) : (uEnd,w v) ∈ P := by
    refine ⟨⟨huEnd,le_rfl⟩,?_⟩
    rw [← himage]
    exact ⟨v,hv,rfl⟩
  have hVI : V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0 := by simpa only [hEnd] using hV
  have hh := hchart (b0c n) eps uIn V0 hc he (by linarith) huA huEnd hV0 D E
    hsol hcenter hdR hdO V hVI
  let Iold := Icc (epsilonVSeam n (b0c n) L eps) 0
  have hcontJ : ContinuousOn J Iold :=
    (renormalizedCoordinate_jacobianContinuous (a := (b0c n)^2) E).mono
      (Icc_subset_Icc le_rfl hV0)
  have hdOld : derivWithin w Iold V = J V :=
    (tildeV_hasDerivWithinAt hVI hcontJ).derivWithin
      (uniqueDiffOn_Icc (by simpa only [hEnd] using hVE) V hVI)
  change A₀⁻¹*4^(-((b0c n)^2+2)) ≤ derivWithin w Iold V ∧
    derivWithin w Iold V ≤ 4*A₀ ∧ A₀⁻¹*4^(-((b0c n)^2+2))*|V| ≤ |w V| ∧
    |w V| ≤ 4*A₀*|V| at hh
  rw [hdOld] at hh
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hLo : A⁻¹ ≤ A₀⁻¹*4^(-((b0c n)^2+2)) := by
    have hpow : (64 : ℝ)⁻¹ ≤ (4 : ℝ)^(-((b0c n)^2+2)) := calc
      _ = (4 : ℝ)^(-3 : ℝ) := by norm_num [Real.rpow_neg,Real.rpow_ofNat]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    dsimp [A]
    rw [mul_inv_rev]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hHi : 4*A₀ ≤ A := by dsimp [A]; linarith
  have hJ : A⁻¹ ≤ J V ∧ J V ≤ A := ⟨hLo.trans hh.1,hh.2.1.trans hHi⟩
  have hJ0 : 0 < J V := (inv_pos.mpr (zero_lt_one.trans_le hA)).trans_le hJ.1
  have hwV : |V| ≤ A*|w V| ∧ |w V| ≤ A*|V| := by
    refine ⟨?_,hh.2.2.2.trans (mul_le_mul_of_nonneg_right hHi (abs_nonneg _))⟩
    have hh' := (mul_le_mul_of_nonneg_right hLo (abs_nonneg V)).trans hh.2.2.1
    rwa [← div_eq_inv_mul, div_le_iff₀ (zero_lt_one.trans_le hA),mul_comm] at hh'
  have hp0 : p.1 < 0 := hp.1.2.trans_lt (uEps_neg he)
  have hpU : |p.1| ≤ 1 := by
    rw [abs_of_neg hp0]
    linarith only [hp.1.1,huIn.1,show U0 ≤ 1 from min_le_left _ _]
  have hpT : |uEps eps| ≤ |p.1| := by
    rw [abs_of_neg hp0,abs_of_neg (uEps_neg he)]
    exact neg_le_neg hp.1.2
  have hshift : |p.1|^a ≤ |p.1|^ae ∧ |p.1|^ae ≤ 4*|p.1|^a := by
    have hs := rrP_parameterShifts hc0 hc1 he.le he16
    have haE : ae = (cEps (b0c n) eps)^2 := rfl
    rw [← hcsq,haE]
    have hu0 := abs_pos.mpr hp0.ne
    refine ⟨Real.rpow_le_rpow_of_exponent_ge hu0 hpU hs.2.2.2.2.1,?_⟩
    have hm : (cEps (b0c n) eps)^2 - (b0c n)^2 = (-((2-eps)*(b0c n)^2))*eps := by
      linarith only [hs.1,show eps*(2-eps)*(b0c n)^2 =
        (2-eps)*(b0c n)^2*eps by ring]
    have hcoef : |(-((2-eps)*(b0c n)^2))| ≤ 2 := by
      rw [abs_neg,abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
      nlinarith only [hc1, mul_nonneg he.le (sq_nonneg (b0c n))]
    calc
      _ = |p.1|^((b0c n)^2) * |p.1|^((cEps (b0c n) eps)^2-(b0c n)^2) := by
        rw [← Real.rpow_add hu0,add_sub_cancel]
      _ ≤ |p.1|^((b0c n)^2) * 2^|(-((2-eps)*(b0c n)^2))| := by
        rw [hm]
        exact mul_le_mul_of_nonneg_left (rrP_powerWidth he hpT hpU _).2 (by positivity)
      _ ≤ |p.1|^((b0c n)^2) * 2^(2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hcoef) (by positivity)
      _ = _ := by norm_num; ring
  let gEnd := fun v => E.OmegaEpsSq (uEnd,v)/partialV E.domainEps E.radiusEps (uEnd,v)
  let rVEnd := fun v => partialV E.domain E.radius (uEnd,v)
  have hdatum : O (uEnd,w V) = gEnd V * rVEnd V / J V := by
    rw [hlapse V hV]
    dsimp [gEnd,rVEnd]
    rw [E.dRadius_eq (hto V hV), div_mul_cancel₀ _ (E.dRadius_pos V (hto V hV)).ne']
  obtain ⟨hga,hra⟩ := strip_approximate_rechart (a := ae) (L := L) hVE hV (hdw V hV) hJ0
    hmap (fun v hv => E.cone v (hto v hv)) hr
    (E.solution.2.2.2.1.differentiableOn (by norm_num)) htrace hdatum
    (E.dRadius_pos V (hto V hV)) hp0
  have hstrip : (p.1,V) ∈ strip2 uIn (uEps eps) (epsilonVSeam n (b0c n) L eps) :=
    ⟨hp.1.1,hp.1.2,hVI.1,hVI.2⟩
  have hrow := (hbulk (b0c n) eps uIn V0 hc he he16 huB huEnd hV0 D E
    hsol hcenter hdR hdO).2.2 (p.1,V) hstrip
  have haE : ae = (cEps (b0c n) eps)^2 := rfl
  rw [← hcsq,haE] at hshift
  have hweights := strip_comparison_weights (abs_pos.mpr hp0.ne) hq hA hB hJ hwV hshift
    ⟨hrow.2.2.2.2.1,hrow.2.2.2.2.2.1⟩
    ⟨hrow.2.2.2.2.2.2.1,hrow.2.2.2.2.2.2.2⟩
  have hpoint : (p.1,w V) = p := Prod.ext rfl hVp
  change gammaApprox L ae uEnd g (p.1,w V) = _ at hga
  change radiusVApprox L ae uEnd g (partialV P r) (p.1,w V) = _ at hra
  rw [hpoint] at hga hra
  change ga p = _ at hga
  change ra p = _ at hra
  rw [hga,hra]
  simp only [hVp,hcsq] at hweights
  dsimp only [d,C,q,ae,uEnd,gEnd,sourceConeCutoff,uEps,cEps] at hweights ⊢
  exact hweights

end CriticalCollapse.RiiEps
