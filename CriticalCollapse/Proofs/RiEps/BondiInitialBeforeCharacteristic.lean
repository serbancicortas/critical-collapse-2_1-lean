module

public import CriticalCollapse.Proofs.RiEps.BondiBeforeCharacteristicWeights
public import CriticalCollapse.Proofs.RiEps.BondiCompactCubic
public import CriticalCollapse.Proofs.RiEps.EpsilonRadiusLower
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
public import CriticalCollapse.Proofs.RiEps.GeometricScales
public import CriticalCollapse.Proofs.RrChainA.CurveComparison

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData Elem Ri211 Riabc272

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, BC3-in), on the
portion of the retained initial cone with v no greater than u_epsilon.
The coefficient depends only on n, Lambda and the fixed cone and
works across the full source epsilon range. The inequalities hold on
the actual Bondi image, including both endpoints of this portion. -/
theorem rieBC3_initialCone_beforeCEps {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ U ∈ Ioc (0 : ℝ) 1,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∃ C > 0,
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ eps ∈ Ioo (0 : ℝ) (min (1/16) (eps1 uIn)),
    let a := uEps eps
    let D := regionIEps uIn a c Lambda eps
    ∀ S : GammaCe.NonCollapsingSolutionData a (vCurveEps c Lambda eps a) eps Lambda,
    S.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn → S.domainEps = D →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    HasCenterData D (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
    let chart := Gt36.bondiMap S.radiusEps
    let BE := chart '' D
    let F := fun q => S.phiEps (Function.invFunOn chart D q)
    ∀ v, (uIn,v) ∈ D → v ≤ a →
      |F (chart (uIn,v))| ≤ C ∧
      |partialV BE F (chart (uIn,v))| ≤ C ∧
      |partialV BE (partialV BE F) (chart (uIn,v))| ≤ C ∧
      |partialV BE (partialV BE (partialV BE F)) (chart (uIn,v))| ≤ C := by
  obtain ⟨UW,hUW,CW,hCW,HW⟩ := rieBC3_outgoingWeights_beforeCEps hn hLambda
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hLambda
  obtain ⟨K,hK,_,_,HK⟩ := epsilonCurveCoefficient_bounds hn hLambda
  let U := min UW UG
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hUW.2
  refine ⟨U,⟨lt_min hUW.1 hUG.1,hU1⟩,?_⟩
  intro uIn hu
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have huW : uIn ∈ Ico (-UW) (0 : ℝ) :=
    ⟨by linarith only [hu.1,min_le_left UW UG],hu.2⟩
  have huG : uIn ∈ Ico (-UG) (0 : ℝ) :=
    ⟨by linarith only [hu.1,min_le_right UW UG],hu.2⟩
  let s : ℝ := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let m := K*|uIn|^(s+2)
  have hm : 0 < m := mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  let M := CW/m+CW/m^2+CW/m^3
  have hM : 0 < M := by dsimp [M]; positivity
  let M0 := |Real.log (|uIn|)|+M
  let M1 := 4*M
  let M2 := (16+64*M)*M
  let M3 := (64+1024*M+3072*M^2)*M
  let C := max (max M0 M1) (max M2 M3)
  have hC : 0 < C := (show 0 < M1 by dsimp [M1]; positivity).trans_le
    ((le_max_right M0 M1).trans (le_max_left _ _))
  refine ⟨C,hC,?_⟩
  intro c hc eps he a D S hdomB hdomE hdB hdE chart BE F v hp hva
  have he16 : eps ≤ 1/16 := he.2.le.trans (min_le_left _ _)
  have ⟨hTop,hwidth,_⟩ := HG c hc uIn huG eps he
  let b := min (vCurveEps c Lambda eps uIn) a
  have hlt : uIn < b := lt_min (hwidth uIn ⟨le_rfl,hTop.le⟩) hTop
  have hb_a : b ≤ a := min_le_right _ _
  have hs (t : ℝ) (ht : t ∈ Icc uIn b) : (uIn,t) ∈ D :=
    ⟨le_rfl,hTop.le,ht.1,ht.2.trans (min_le_left _ _)⟩
  have hb := hs b ⟨hlt.le,le_rfl⟩
  have ha : a < 0 := uEps_neg he.1
  have heW : eps ∈ Ioc (0:ℝ) (1/16) := ⟨he.1,he16⟩
  have hpar := Ria279.r63b3srcClipped_epsParameters8 hn hLambda hc he.1.le he16
  have hbox := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hpar
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hbox.1])
  have hce1 : |cEps c eps| ≤ 1 := by
    nlinarith only [sq_abs (cEps c eps),hbox.2.1,abs_nonneg (cEps c eps)]
  have hce2 : (cEps c eps)^2 ≤ s := by
    unfold cEps
    rw [mul_pow,hc]
    have h : (1-eps)^2 ≤ 1 := by nlinarith only [he.1,he16]
    exact mul_le_of_le_one_left (by simpa only [hc] using sq_nonneg c) h
  have hUm : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu1]
  have hbK := epsilonRegion_mem_lowerCurve hK (HK c eps hc he.1.le he16).1 hce hce2 ha hb hUm
  have hbmin : b ≤ -m := hbK.2.2.2
  have hmin (t : ℝ) (ht : t ∈ Icc uIn b) : m ≤ |t| := by
    rw [abs_of_neg (ht.2.trans_lt (hb_a.trans_lt ha))]
    linarith only [ht.2,hbmin]
  let phi := S.phiEps
  let r := S.radiusEps
  have heS := S.solutionEps
  rw [hdomE] at heS
  have hr3 : ContDiffOn ℝ 3 r D := heS.2.2.2.1.of_le (by norm_num)
  have hf3 : ContDiffOn ℝ 3 phi D := heS.2.2.2.2.1
  have hf2 := contDiffOn_partialV (n := 2) hf3 heS.2.1
  have hf1 := contDiffOn_partialV (n := 1) hf2 heS.2.1
  have hf0 := contDiffOn_partialV (n := 0) hf1 heS.2.1
  have hr2 := contDiffOn_partialV (n := 2) hr3 heS.2.1
  have hr1 := contDiffOn_partialV (n := 1) hr2 heS.2.1
  have hr0 := contDiffOn_partialV (n := 0) hr1 heS.2.1
  have hrows (t : ℝ) (ht : t ∈ Ioo uIn b) :
      |partialV D phi (uIn,t)| ≤ M ∧
      |partialV D (partialV D phi) (uIn,t)| ≤ M ∧
      |partialV D (partialV D (partialV D phi)) (uIn,t)| ≤ M ∧
      |partialV D (partialV D r) (uIn,t)| ≤ M ∧
      |partialV D (partialV D (partialV D r)) (uIn,t)| ≤ M := by
    have htc := Ioo_subset_Icc_self ht
    obtain ⟨_,hfV,hfVV,hfVVV,hrVV,hrVVV⟩ :=
      HW c hc uIn huW eps heW heS hdE (uIn,t) (hs t htc) ht.1 (ht.2.trans_le hb_a).le
    have h1 := div_le_div_of_nonneg_left hCW.le hm (hmin t htc)
    have h2 := div_le_div_of_nonneg_left hCW.le (pow_pos hm 2)
      (pow_le_pow_left₀ hm.le (hmin t htc) 2)
    have h3 := div_le_div_of_nonneg_left hCW.le (pow_pos hm 3)
      (pow_le_pow_left₀ hm.le (hmin t htc) 3)
    have hM1 : 0 ≤ CW/m := by positivity
    have hM2 : 0 ≤ CW/m^2 := by positivity
    have hM3 : 0 ≤ CW/m^3 := by positivity
    have h1M : CW/m ≤ M := by dsimp [M]; linarith only [hM2,hM3]
    have h2M : CW/m^2 ≤ M := by dsimp [M]; linarith only [hM1,hM3]
    have h3M : CW/m^3 ≤ M := by dsimp [M]; linarith only [hM1,hM2]
    exact ⟨hfV.trans (h1.trans h1M),hfVV.trans (h2.trans h2M),hfVVV.trans (h3.trans h3M),
      hrVV.trans (h2.trans h2M),hrVVV.trans (h3.trans h3M)⟩
  have hclosed {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f D)
      (hh : ∀ t ∈ Ioo uIn b, |f (uIn,t)| ≤ M) (t : ℝ) (ht : t ∈ Icc uIn b) :
      |f (uIn,t)| ≤ M := by
    have hc := (hf.comp (continuous_const.prodMk continuous_id).continuousOn hs).abs
    have htcl : t ∈ closure (Ioo uIn b) := by rwa [closure_Ioo hlt.ne]
    exact ContinuousWithinAt.closure_le htcl ((hc t ht).mono Ioo_subset_Icc_self)
      continuousWithinAt_const hh
  have hv : v ∈ Icc uIn b := ⟨hp.2.2.1,le_min hp.2.2.2 hva⟩
  have h1 := hclosed hf2.continuousOn (fun t ht => (hrows t ht).1) v hv
  have h2 := hclosed hf1.continuousOn (fun t ht => (hrows t ht).2.1) v hv
  have h3 := hclosed hf0.continuousOn (fun t ht => (hrows t ht).2.2.1) v hv
  have hr2M := hclosed hr1.continuousOn (fun t ht => (hrows t ht).2.2.2.1) v hv
  have hr3M := hclosed hr0.continuousOn (fun t ht => (hrows t ht).2.2.2.2) v hv
  have hvalue : |phi (uIn,v)| ≤ M0 := by
    have hp0 := hs uIn ⟨le_rfl,hlt.le⟩
    have hdata := (hdE.2 _ hp0 rfl).2.1
    have hcentre : |phi (uIn,uIn)| ≤ |Real.log (|uIn|)| := by
      change phi (uIn,uIn) = phiCenterLog (cEps c eps) uIn at hdata
      rw [hdata,phiCenterLog,abs_mul,abs_neg,abs_of_neg hu.2]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hce1 (abs_nonneg (Real.log (-uIn)))
    have hSeg (t : ℝ) (ht : t ∈ uIcc uIn v) : (uIn,t) ∈ D := by
      rw [uIcc_of_le hv.1] at ht
      exact hs t ⟨ht.1,ht.2.trans hv.2⟩
    have hFTC := Energy2.integral_partialV_segment heS.2.1 (hf3.of_le (by norm_num)) hSeg
    have hcont : ContinuousOn (fun t => |partialV D phi (uIn,t)|) (Icc uIn v) :=
      (hf2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => hs t ⟨ht.1,ht.2.trans hv.2⟩)).abs
    have hi := intervalIntegral.integral_mono_on hv.1
      (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hv.1) intervalIntegrable_const
      (fun t ht => hclosed hf2.continuousOn (fun t ht => (hrows t ht).1) t ⟨ht.1,ht.2.trans hv.2⟩)
    rw [intervalIntegral.integral_const] at hi
    have hwidth1 : v-uIn ≤ 1 := by linarith only [hu1,hv.2.trans_lt (hb_a.trans_lt ha)]
    have hdiff : |phi (uIn,v)-phi (uIn,uIn)| ≤ M := by
      rw [← hFTC]
      exact (intervalIntegral.abs_integral_le_integral_abs hv.1).trans
        (hi.trans (by simpa only [smul_eq_mul,one_mul] using
          mul_le_mul_of_nonneg_right hwidth1 hM.le))
    change |phi (uIn,v)| ≤ |Real.log (|uIn|)|+M
    linarith only [abs_sub_abs_le_abs_sub (phi (uIn,v)) (phi (uIn,uIn)),hdiff,hcentre]
  have hK0 : 0 < curveCoeffEps c Lambda 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hLambda) (by norm_num)
  have hP : ∀ p ∈ D, 1/4 ≤ partialV D r p := by
    have hde := hdE
    rw [← hdomE] at hde
    have hh := epsilon_radiusLower_from_sourceData hLambda.le hK0 hce ha S hdomB hdomE rfl hdB hde
    rw [hdomE] at hh
    exact fun p hp => (by norm_num : (1:ℝ)/4 ≤ 1/2).trans (hh p hp).1
  obtain ⟨hcompact,hsections⟩ := epsilonRegion_compact_slices uIn a c Lambda eps
  have ⟨_,H⟩ := bcl_on_compactBondiImage heS.2.1 hcompact hsections hr3 hf3 hP
  obtain ⟨hval,_,_,_,H1,H2,H3,_⟩ := H (uIn,v) hp
  change F (chart (uIn,v)) = phi (uIn,v) at hval
  refine ⟨?_,?_,?_,?_⟩
  · rw [hval]
    exact hvalue.trans ((le_max_left M0 M1).trans (le_max_left _ _))
  · exact H1.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
      ((le_max_right M0 M1).trans (le_max_left _ _)))
  · refine H2.trans ?_
    calc
      _ ≤ 16*M+64*M*M := by gcongr
      _ = M2 := by dsimp [M2]; ring
      _ ≤ C := (le_max_left M2 M3).trans (le_max_right _ _)
  · refine H3.trans ?_
    calc
      _ ≤ 64*M+768*M*M+256*M*M+3072*M^2*M := by gcongr
      _ = M3 := by dsimp [M3]; ring
      _ ≤ C := (le_max_right M2 M3).trans (le_max_right _ _)

end CriticalCollapse.RiEps
