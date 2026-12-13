module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete
public import CriticalCollapse.Proofs.B0ChainB.SourceExports
public import CriticalCollapse.Proofs.Mono.Monotone
public import CriticalCollapse.Proofs.MgEndA.RadiusOwner
public import CriticalCollapse.Proofs.B0ChainB.PaperChart

@[expose] public section
namespace CriticalCollapse.FrontierMG
open Set B0 Elem B0x287 CextO
open scoped ContDiff

/-- Graph node MG-APP-DATA#radius-map-data.
The nontrapped physical background has strictly positive outgoing radius
derivative. The wave equation rules out a zero derivative at positive
radius, since the outgoing derivative decreases toward (u=0). -/
private theorem physicalRadiusDerivative_pos {n : ℕ} (hn : 4 ≤ n) {Λ uIn V₀ : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ)
    (hCentreR : ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0)
    (hCentreV : ∀ u ∈ Ico uIn 0,
      partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
        (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hNt : ¬ HasTrappedCircle (b0P n uIn V₀) r) :
    (∀ p ∈ b0D uIn, 1/2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p) ∧
    ∀ p ∈ b0P n uIn V₀, 0 < partialV (b0P n uIn V₀) r p := by
  let D := b0P n uIn V₀
  obtain ⟨hpaper,hChart⟩ := B0ChainB.paperChart_solutionAndPartialV hn huIn hV₀ hsol
  have hdiag (u : ℝ) (hu : u ∈ Ico uIn 0) : (u,u) ∈ b0D uIn := ⟨hu.1,le_rfl,hu.2⟩
  have hMono := B0.b0Mono hΛ (hpaper.2.2.2.1.of_le (by norm_num))
    hpaper.2.2.2.2.2.1 (fun p hp => (hpaper.2.2.2.2.2.2 p hp).2.1)
    hCentreR (fun u hu => (hChart (u,u) (hdiag u hu)).trans (hCentreV u hu))
  have hnonneg (p : ℝ × ℝ) (hp : p ∈ D) : 0 ≤ partialV D r p :=
    le_of_not_gt (fun hn => hNt ⟨p,hp,hn⟩)
  have hposExt (p : ℝ × ℝ) (hp : p ∈ D) (hV : 0 ≤ p.2) : 0 < r p := by
    let v := p.1/2
    have hv0 : v < 0 := by dsimp [v]; linarith [hp.2.1]
    have hvu : p.1 < v := by dsimp [v]; linarith [hp.2.1]
    have hvD : (p.1,v) ∈ b0D uIn := ⟨hp.1,hvu.le,hv0⟩
    have hVmono : b0VGamma n p.1 < b0Vchart n v :=
      (b0Vchart_lt_iff (by omega : 1 ≤ n) hp.2.1 hv0).2 hvu
    have hVle : b0Vchart n v ≤ p.2 := (b0Vchart_neg hv0).le.trans hV
    have hm : MapsTo (fun V => (p.1,V)) (Icc (b0Vchart n v) p.2) D :=
      fun V hV => ⟨hp.1,hp.2.1,hVmono.le.trans hV.1,hV.2.trans hp.2.2.2⟩
    have hmono : MonotoneOn (fun V => r (p.1,V)) (Icc (b0Vchart n v) p.2) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (hsol.2.2.2.1.continuousOn.comp (by fun_prop) hm)
        (f' := fun V => partialV D r (p.1,V)) ?_ ?_
      · intro V hV
        have hq := interior_subset hV
        exact B0.hasDerivWithinAt_vslice
          (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hm hq)) (hm.mono_left interior_subset)
      · exact fun V hV => hnonneg _ (hm (interior_subset hV))
    have hrMid : 0 < r (p.1,b0Vchart n v) :=
      (half_pos (sub_pos.mpr hvu)).trans_le (hMono _ hvD).2.2
    exact hrMid.trans_le (hmono ⟨le_rfl,hVle⟩ ⟨hVle,le_rfl⟩ hVle)
  refine ⟨fun p hp => (hMono p hp).2.1,?_⟩
  intro p hp
  rcases lt_or_ge p.2 0 with hneg | hnon
  · have him : p ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D (by omega)]
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩
    obtain ⟨q,hq,rfl⟩ := him
    have hJ := (CovRootA.centreChartJacobian hn hq.2.2).1
    have hv : 0 < partialV (b0D uIn) (fun q => r (toUV n q)) q :=
      (by norm_num : (0:ℝ) < 1/2).trans_le ((hMono q hq).2.1)
    rw [hChart q hq] at hv
    exact (div_pos_iff.mp hv).resolve_right (fun h => (not_lt_of_ge hJ.le) h.2) |>.1
  · let b := p.1/2
    have hb : p.1 < b := by dsimp [b]; linarith [hp.2.1]
    have hb0 : b < 0 := by dsimp [b]; linarith [hp.2.1]
    have hm : MapsTo (fun u => (u,p.2)) (Icc p.1 b) D :=
      fun u hu => ⟨hp.1.trans hu.1,hu.2.trans_lt hb0,
        (b0Vchart_neg (hu.2.trans_lt hb0)).le.trans hnon,hp.2.2.2⟩
    have hAnti : StrictAntiOn (fun u => partialV D r (u,p.2)) (Icc p.1 b) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
        ((DoubleNull.contDiffOn_partialV (n := 1)
          (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1).continuousOn.comp
          (by fun_prop) hm)
        (f' := fun u => partialU D (partialV D r) (u,p.2)) ?_ ?_
      · intro u hu
        exact B0.hasDerivWithinAt_uslice
          (DoubleNull.differentiableWithinAt_partialV
            (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 (hm (interior_subset hu)))
          (hm.mono_left interior_subset)
      · intro u hu
        have hq := hm (interior_subset hu)
        have hWave := (hsol.2.2.2.2.2.2 (u,p.2) hq).2.1
        have hOm := hsol.2.2.2.2.2.1 (u,p.2) hq
        have hr := hposExt (u,p.2) hq hnon
        linarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hΛ hOm) hr]
    have hbmem : b ∈ Icc p.1 b := ⟨hb.le,le_rfl⟩
    exact (hnonneg _ (hm hbmem)).trans_lt (hAnti ⟨le_rfl,hb.le⟩ hbmem hb)

/-- Graph node MG-APP-DATA#radius-map-data.
Construct both within-domain inverses and restrict them to their source
ranges. -/
private theorem radiusMap_on_cone {n : ℕ} (hn : 4 ≤ n) {Λ uIn V₀ : ℝ}
    (hΛ : Λ < 0) (hV₀ : 0 < V₀)
    (hin : |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))))
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ)
    (hSmooth : ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn))
    (hCentreR : ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0)
    (hPaperSlope : ∀ p ∈ b0D uIn, 1/2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p)
    (hpos : ∀ p ∈ b0P n uIn V₀, 0 < partialV (b0P n uIn V₀) r p)
    (ε : ℝ) (hε : 0 < ε) (hu : uEps ε ∈ Ico uIn 0) :
      let u := uEps ε
      let vC := b0vC n Λ u
      let VC := b0VC n Λ u
      let R := forwardRadius r V₀ ε
      let rC := r (u,VC)
      StrictMonoOn (fun V => r (u,V)) (forwardConeInterval n V₀ ε) ∧
      (fun V => r (u,V)) '' forwardConeInterval n V₀ ε = Icc 0 R ∧
      r (u,b0VGamma n u) = 0 ∧
      StrictMonoOn (fun v => r (toUV n (u,v))) (Ico u 0) ∧
      ContDiffOn ℝ ∞ (fun v => r (toUV n (u,v))) (Ico u 0) ∧
      ContDiffOn ℝ 4 (fun V => r (u,V)) (Icc VC V₀) ∧
      ContDiffOn ℝ ∞ (MgEndA.paperAreaInverse n r ε) (Ico 0 (r (toUV n (u,vC)))) ∧
      ContDiffOn ℝ ∞ (MgEndA.paperAreaInverse n r ε) (Ico 0 (r (u,0))) ∧
      ContDiffOn ℝ 4 (forwardAreaInverse n r V₀ ε) (Icc rC R) ∧
      (∀ ρ ∈ Ico 0 (r (u,0)) ∩ Icc rC R,
        b0Vchart n (MgEndA.paperAreaInverse n r ε ρ) = forwardAreaInverse n r V₀ ε ρ) ∧
      (Ico 0 (r (u,0)) ∩ Icc rC R).Nonempty ∧
      ContDiffOn ℝ 3 (forwardDatum n r φ V₀ ε) (Icc 0 R) := by
  dsimp only
  have huIn0 : uIn < 0 := hu.1.trans_lt hu.2
  let I := forwardConeInterval n V₀ ε
  let J := Ico (uEps ε) 0
  let Rv := fun V => r (uEps ε,V)
  let Rp := fun v => r (toUV n (uEps ε,v))
  have hmap : MapsTo (fun V : ℝ => (uEps ε,V)) I (b0P n uIn V₀) :=
    fun V hV => ⟨hu.1,hu.2,hV.1,hV.2⟩
  have hr : ContDiffOn ℝ 4 Rv I :=
    hsol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hf : ContDiffOn ℝ 3 (fun V => φ (uEps ε,V)) I :=
    hsol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have huDiff := uniqueDiffOn_Icc (Mga268.mgApp_cone_endpoints (n := n) hε hV₀)
  have hd V (hV : V ∈ I) : 0 < derivWithin Rv I V := by
    rw [(B0.hasDerivWithinAt_vslice
      (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hmap hV)) hmap).derivWithin
        (huDiff V hV)]
    exact hpos _ (hmap hV)
  have hzero := hCentreR _ hu
  obtain ⟨hv,hIm,hvInv,hvLeft,hData⟩ :=
    Mgapp295.mgAppData_radiusChart hε hV₀ hr hzero hd hf
  have hvC := hr
  have hpmap : MapsTo (fun v : ℝ => (uEps ε,v)) J (b0D uIn) :=
    fun v hv => ⟨hu.1,hv.1,hv.2⟩
  have hvSmooth : ContDiffOn ℝ ∞ Rp J :=
    hSmooth.comp (contDiffOn_const.prodMk contDiffOn_id) hpmap
  have hpDer (v : ℝ) (hV : v ∈ J) : 0 < derivWithin Rp J v := by
    have hD := hSmooth.differentiableOn (by simp) _ (hpmap hV)
    rw [(B0.hasDerivWithinAt_vslice hD hpmap).derivWithin (uniqueDiffOn_Ico _ _ _ hV)]
    exact (by norm_num : (0:ℝ) < 1/2).trans_le (hPaperSlope _ (hpmap hV))
  have hexp := B0.chartExp_pos (by omega : 1 ≤ n)
  have hz : b0Vchart n 0 = 0 := by
    simp only [b0Vchart,abs_zero,Real.zero_rpow hexp.ne',neg_zero]
  have hVc : Continuous (b0Vchart n) :=
    (continuous_abs.rpow_const (fun _ => Or.inr hexp.le)).neg
  have hVpc : MapsTo (b0Vchart n) (Icc (uEps ε) 0) I := by
    intro v hv
    constructor
    · change -|uEps ε| ^ (1/(2*(n:ℝ))) ≤ -|v| ^ (1/(2*(n:ℝ)))
      apply neg_le_neg
      apply Real.rpow_le_rpow (abs_nonneg v) _ hexp.le
      rw [abs_of_nonpos hv.2,abs_of_neg hu.2]
      linarith only [hv.1]
    · change -|v| ^ (1/(2*(n:ℝ))) ≤ V₀
      exact (neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg v) _)).trans hV₀.le
  have hVmono : StrictMonoOn (b0Vchart n) (Icc (uEps ε) 0) := by
    intro v hv w hw hvw
    rcases lt_or_eq_of_le hw.2 with hw0 | rfl
    · exact (b0Vchart_lt_iff (by omega : 1 ≤ n) (hvw.trans hw0) hw0).2 hvw
    · rw [hz]
      exact b0Vchart_neg hvw
  have hpcc : ContinuousOn Rp (Icc (uEps ε) 0) :=
    hvC.continuousOn.comp hVc.continuousOn hVpc
  have hpMono : StrictMonoOn Rp (Icc (uEps ε) 0) :=
    fun v hv' w hw' h => hv (hVpc hv') (hVpc hw') (hVmono hv' hw' h)
  have hvMono := hpMono.mono Ico_subset_Icc_self
  have hpIm : Rp '' J = Ico 0 (r (uEps ε,0)) := by
    have h := hpcc.image_Ico_of_strictMonoOn hu.2.le hpMono
    simpa only [Rp,toUV,show r (uEps ε,b0Vchart n (uEps ε)) = 0 from hzero,hz] using h
  have hnt : J.Nontrivial :=
    ⟨uEps ε,⟨le_rfl,hu.2⟩,(uEps ε)/2,⟨by linarith only [hu.2],by linarith only [hu.2]⟩,
      by linarith only [hu.2]⟩
  have hvInvInf : ContDiffOn ℝ ∞ (MgEndA.paperAreaInverse n r ε) (Ico 0 (r (uEps ε,0))) := by
    apply contDiffOn_infty.mpr
    intro k
    have hsm := hvSmooth.of_le (show ((k+1 : ℕ) : WithTop ℕ∞) ≤ ∞ by simp)
    have h := (Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Ico hnt
      hsm (by omega) hpDer).contDiffOn_inv.of_le (show (k : WithTop ℕ∞) ≤ k+1 by simp)
    rw [hpIm] at h
    exact h
  have hAgree (ρ : ℝ) (hρ : ρ ∈ Ico 0 (r (uEps ε,0))) :
      b0Vchart n (MgEndA.paperAreaInverse n r ε ρ) = forwardAreaInverse n r V₀ ε ρ := by
    have hρ' : ρ ∈ Rp '' J := by rw [hpIm]; exact hρ
    have hm := (surjOn_image Rp J).mapsTo_invFunOn hρ'
    have hh := hvLeft _ (hVpc (Ico_subset_Icc_self hm))
    change forwardAreaInverse n r V₀ ε (Rp (MgEndA.paperAreaInverse n r ε ρ)) = _ at hh
    have hright := (surjOn_image Rp J).rightInvOn_invFunOn hρ'
    change Rp (MgEndA.paperAreaInverse n r ε ρ) = ρ at hright
    rw [hright] at hh
    exact hh.symm
  have hc := ((b0Par_P1 n hn hΛ huIn0).mpr hin) (uEps ε) hu
  have hn1 : 1 ≤ n := by omega
  have hvc : b0vC n Λ (uEps ε) < 0 := b0vC_neg n hΛ hu.2
  have hVCn : b0VC n Λ (uEps ε) < 0 := b0Vchart_neg hvc
  have hlev : b0VGamma n (uEps ε) ≤ b0VC n Λ (uEps ε) :=
    ((b0Vchart_lt_iff hn1 hu.2 hvc).mpr hc).le
  have hVC : b0VC n Λ (uEps ε) ∈ forwardConeInterval n V₀ ε :=
    ⟨hlev,hVCn.le.trans hV₀.le⟩
  have hVzero : (0:ℝ) ∈ forwardConeInterval n V₀ ε := ⟨hlev.trans hVCn.le,hV₀.le⟩
  have hradC : 0 ≤ r (uEps ε,b0VC n Λ (uEps ε)) := by
    have hh := mem_image_of_mem (fun V => r (uEps ε,V)) hVC
    rw [hIm] at hh
    exact hh.1
  have hradC0 := hv hVC hVzero hVCn
  refine ⟨hv,hIm,hzero,hvMono,hvSmooth,
    hvC.mono (Icc_subset_Icc hlev le_rfl),?_,hvInvInf,
    hvInv.mono (Icc_subset_Icc hradC le_rfl),
    fun ρ hρ => hAgree ρ hρ.1,?_,hData⟩
  · exact hvInvInf.mono (Ico_subset_Ico le_rfl hradC0.le)
  · have hCimg := mem_image_of_mem (fun V => r (uEps ε,V)) hVC
    rw [hIm] at hCimg
    exact ⟨_,⟨hCimg.1,hradC0⟩,⟨le_rfl,hCimg.2⟩⟩

/-- Graph node MG-APP-DATA#radius-map-data.
The inverse charts and the closed-interval datum apply to each supplied
nontrapped B0 background in its centre-normalized charts. -/
theorem mgAppData_radiusMapData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ uIn V₀ : ℝ, uIn < 0 → 0 < V₀ →
    |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1))) →
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ →
      ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) →
      (∀ u ∈ Ico uIn 0, r (u,b0VGamma n u) = 0 ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
      (¬ HasTrappedCircle (b0P n uIn V₀) r) →
      ∀ ε > 0, uEps ε ∈ Ico uIn 0 →
      let u := uEps ε
      let vC := b0vC n Λ u
      let VC := b0VC n Λ u
      let R := forwardRadius r V₀ ε
      let rC := r (u,VC)
      StrictMonoOn (fun V => r (u,V)) (forwardConeInterval n V₀ ε) ∧
      (fun V => r (u,V)) '' forwardConeInterval n V₀ ε = Icc 0 R ∧
      r (u,b0VGamma n u) = 0 ∧
      StrictMonoOn (fun v => r (toUV n (u,v))) (Ico u 0) ∧
      ContDiffOn ℝ ∞ (fun v => r (toUV n (u,v))) (Ico u 0) ∧
      ContDiffOn ℝ 4 (fun V => r (u,V)) (Icc VC V₀) ∧
      ContDiffOn ℝ ∞ (MgEndA.paperAreaInverse n r ε) (Ico 0 (r (toUV n (u,vC)))) ∧
      ContDiffOn ℝ ∞ (MgEndA.paperAreaInverse n r ε) (Ico 0 (r (u,0))) ∧
      ContDiffOn ℝ 4 (forwardAreaInverse n r V₀ ε) (Icc rC R) ∧
      (∀ ρ ∈ Ico 0 (r (u,0)) ∩ Icc rC R,
        b0Vchart n (MgEndA.paperAreaInverse n r ε ρ) = forwardAreaInverse n r V₀ ε ρ) ∧
      (Ico 0 (r (u,0)) ∩ Icc rC R).Nonempty ∧
      ContDiffOn ℝ 3 (forwardDatum n r φ V₀ ε) (Icc 0 R) := by
  intro uIn V₀ huIn hV₀ hgap Ω r φ hsol hSmooth hCenter hNt
  have hz := fun u hu => (hCenter u hu).1
  obtain ⟨hPaper,hPos⟩ := physicalRadiusDerivative_pos hn hΛ huIn hV₀ hsol hz
    (fun u hu => (hCenter u hu).2) hNt
  exact fun ε hε hu => radiusMap_on_cone hn hΛ hV₀ hgap hsol hSmooth hz hPaper hPos ε hε hu

/-- Graph node MG-APP-DATA#radius-map-data.
The two source charts, with the common inverse on their actual overlap,
are obtained on the same physical background supplied by B0-EXTPOS. -/
theorem mgAppData_radiusMapData_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          r (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
          φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ ε > 0, uEps ε ∈ Ico uIn 0 →
      let u := uEps ε
      let vC := b0vC n Λ u
      let VC := b0VC n Λ u
      let R := forwardRadius r V₀ ε
      let rC := r (u,VC)
      StrictMonoOn (fun V => r (u,V)) (forwardConeInterval n V₀ ε) ∧
      (fun V => r (u,V)) '' forwardConeInterval n V₀ ε = Icc 0 R ∧
      r (u,b0VGamma n u) = 0 ∧
      StrictMonoOn (fun v => r (toUV n (u,v))) (Ico u 0) ∧
      ContDiffOn ℝ ∞ (fun v => r (toUV n (u,v))) (Ico u 0) ∧
      ContDiffOn ℝ 4 (fun V => r (u,V)) (Icc VC V₀) ∧
      ContDiffOn ℝ ∞ (MgEndA.paperAreaInverse n r ε) (Ico 0 (r (toUV n (u,vC)))) ∧
      ContDiffOn ℝ ∞ (MgEndA.paperAreaInverse n r ε) (Ico 0 (r (u,0))) ∧
      ContDiffOn ℝ 4 (forwardAreaInverse n r V₀ ε) (Icc rC R) ∧
      (∀ ρ ∈ Ico 0 (r (u,0)) ∩ Icc rC R,
        b0Vchart n (MgEndA.paperAreaInverse n r ε ρ) = forwardAreaInverse n r V₀ ε ρ) ∧
      (Ico 0 (r (u,0)) ∩ Icc rC R).Nonempty ∧
      ContDiffOn ℝ 3 (forwardDatum n r φ V₀ ε) (Icc 0 R) := by
  obtain ⟨U₀,Vstar,hU₀,hVstar,source⟩ := B0ChainB.b0Extpos_source n hn Λ hΛ
  let gap := b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))
  have hgap : 0 < gap := Real.rpow_pos_of_pos (b0K_pos n hΛ) _
  refine ⟨min U₀ (gap/2),Vstar,lt_min hU₀ (by positivity),hVstar,?_⟩
  intro uIn V₀ huIn huIn0 hV₀ hV
  obtain ⟨Ω,r,φ,hsol,hpos⟩ := source uIn V₀ (huIn.trans (min_le_left _ _)) huIn0 hV₀ hV
  refine ⟨Ω,r,φ,hsol,?_⟩
  intro ε hε hu
  have hin : |uIn| < gap :=
    (huIn.trans (min_le_right _ _)).trans_lt (by linarith)
  have hmono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ huIn0 hV₀ hsol
  exact radiusMap_on_cone hn hΛ hV₀ hin hsol.1
    (contDiffOn_infty.mpr fun k => (hsol.2.1 k).2.1)
    (fun u hu => (hsol.2.2 u hu).1)
    (fun q hq => (hmono q hq).2.1)
    (MgEndA.mgApp_radiusPositive_of_inputs hn hΛ huIn0 hV₀ hsol hpos) ε hε hu

/-- Graph node MG-APP-DATA#radius-map-data.
The two short ranges printed in the derivation have empty intersection:
the transition identifies the two occurrences of the breakpoint. -/
theorem radiusMap_printedOverlap_empty (n : ℕ) (Λ u R : ℝ) (r : ℝ × ℝ → ℝ) :
    Ico 0 (r (toUV n (u,b0vC n Λ u))) ∩ Icc (r (u,b0VC n Λ u)) R = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ρ hρ
  exact (not_lt_of_ge hρ.2.1) hρ.1.2

end CriticalCollapse.FrontierMG
