module

public import CriticalCollapse.Proofs.RiEps.SecondLapseOnSource
public import CriticalCollapse.Proofs.RiEps.MixedLapseOnSource
public import CriticalCollapse.Proofs.RiEps.OutgoingLogGammaOnSource
public import CriticalCollapse.Proofs.RiEps.GammaSourceClosed
public import CriticalCollapse.Proofs.RiEps.BackgroundGammaCampaign
public import CriticalCollapse.Proofs.RiEps.GammaDifferenceCompletion

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211 Rrx294

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3): all three incoming gamma
difference estimates from the source lapse and radius estimates, the
G01 result, and the logarithmically sharp lower gamma intermediates. -/
theorem rieDU_gamma_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ C2 > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q / partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q / partialV D S.radiusEps q
      ∀ p ∈ D,
        |partialU D (fun q => ge q-g q) p| ≤
          C*eps*theta⁻¹/|p.1| *|p.1/p.2|^(c^2+4*theta) ∧
        |partialU D (partialV D (fun q => ge q-g q)) p| ≤
          C*eps*theta⁻¹^2/(|p.1| *|p.2|)*|p.1/p.2|^(c^2+4*theta) ∧
        |partialU D (partialU D (fun q => ge q-g q)) p| ≤
          C*eps*theta⁻¹^2/|p.1|^2*|p.1/p.2|^(c^2+4*theta) := by
  intro theta
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  have ht0 := ht.1
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one (by positivity)).2 (by
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hnR]))
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨Q,hQ,TQ,hTQ,UQ,hUQ,eQ,heQ,HQ⟩ := rieDU_mixedLapse_onSource hn hL ht
  obtain ⟨J,hJ,TJ,hTJ,UJ,hUJ,eJ,heJ,HJ⟩ := rieDU_secondLapse_onSource hn hL heta
  obtain ⟨K,hK,TK,hTK,UK,hUK,eK,heK,HK⟩ := rieDU_incomingLapse_onSource hn hL ht
  obtain ⟨G,hG,UG,hUG,eG,heG,HG⟩ := rieG01_source hn hL ht
  obtain ⟨E,hE,UE,hUE,eE,heE,HE⟩ := rieDU_outgoingLogGamma_onSource hn hL ht
  obtain ⟨W,hW,HW⟩ := epsilonRegion_uniform_productScales hn hL
  obtain ⟨UF,hUF,F,hF,HF⟩ := background_gamma_campaign hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let U := min UA (min UR (min UM (min UQ (min UJ (min UK (min UG (min UE (min UF UO))))))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eR (min eM (min eQ (min eJ (min eK (min eG (min eE eP))))))
  let C2 := max TQ (max TJ TK)
  let B := 1+Q+J+K+G+E+R+W+F+F*E+|L/2|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFE : 0 ≤ F*E := by positivity
  have hL0 := abs_nonneg (L/2)
  have hQB : Q ≤ B := by dsimp only [B]; linarith only [hJ,hK,hG,hE,hR,hW,hF,hFE,hL0]
  have hJB : J ≤ B := by dsimp only [B]; linarith only [hQ,hK,hG,hE,hR,hW,hF,hFE,hL0]
  have hKB : K ≤ B := by dsimp only [B]; linarith only [hQ,hJ,hG,hE,hR,hW,hF,hFE,hL0]
  have hGB : G ≤ B := by dsimp only [B]; linarith only [hQ,hJ,hK,hE,hR,hW,hF,hFE,hL0]
  have hEB : E ≤ B := by dsimp only [B]; linarith only [hQ,hJ,hK,hG,hR,hW,hF,hFE,hL0]
  have hRB : R ≤ B := by dsimp only [B]; linarith only [hQ,hJ,hK,hG,hE,hW,hF,hFE,hL0]
  have hWB : W ≤ B := by dsimp only [B]; linarith only [hQ,hJ,hK,hG,hE,hR,hF,hFE,hL0]
  have hFB : F ≤ B := by dsimp only [B]; linarith only [hQ,hJ,hK,hG,hE,hR,hW,hFE,hL0]
  have hFEB : F*E ≤ B := by dsimp only [B]; linarith only [hQ,hJ,hK,hG,hE,hR,hW,hF,hL0]
  have hLB : |L/2| ≤ B := by dsimp only [B]; linarith only [hQ,hJ,hK,hG,hE,hR,hW,hF,hFE]
  have hB1 : 1 ≤ B := by dsimp only [B]; linarith only [hQ,hJ,hK,hG,hE,hR,hW,hF,hFE,hL0]
  obtain ⟨C,hC,H⟩ := gammaDifference_threeU_from_lowerRows B hB
  have he16' : e ≤ 1/16 := (show e ≤ eQ by simp only [e,min_le_iff,le_refl,or_true,true_or]).trans heQ.2
  have heP' : e ≤ eP := by simp only [e,min_le_iff,le_refl,or_true,true_or]
  refine ⟨C,hC,C2,hTQ.trans_le (le_max_left _ _),U,
    lt_min hUA (lt_min hUR (lt_min hUM (lt_min hUQ (lt_min hUJ (lt_min hUK
      (lt_min hUG (lt_min hUE (lt_min hUF.1 hUO.1)))))))),
    e,⟨lt_min heR (lt_min heM (lt_min heQ.1 (lt_min heJ.1 (lt_min heK.1
      (lt_min heG.1 (lt_min heE (by dsimp [eP]; positivity))))))),he16'⟩,?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D gb ge p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have liftT {Z : ℝ} (hZ : 0 < Z) (h : Z ≤ C2) :
      |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Z) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hUA1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have hcut : |uIn| ≤ UF := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1,show U ≤ UF by simp only [U,min_le_iff,le_refl,or_true,true_or]]
  have he0 := he.1.le
  have h16 := (he.2.trans_le ((min_le_left _ _).trans he16')).le
  have he1 : eps ≤ 1 := h16.trans (by norm_num)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he.1.le h16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomE,hdomB]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 h16 hu1
      (he.2.trans_le ((min_le_left _ _).trans heP')).le
  have hsE := S.solutionEps
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hclosure : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hdomE]
    exact (HO c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
      eps (liftE he16')).2.2
  have Hbg := HA U e (min_le_left _ _) he16' heP' c hc uIn hu eps he S hdomB hdomE hdB
  have Hm := HM c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hdomB hdomE hdB hdE
  have Hr := HR c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    eps (liftE (min_le_left _ _)) S hdomB hdomE hdB hdE p hp
  have Hl := HQ c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    (liftT hTQ (le_max_left _ _)) eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or]))
    S hdomB hdomE hdB hdE p hp
  have Hll := HJ c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    (liftT hTJ ((le_max_left _ _).trans (le_max_right _ _)))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hdomB hdomE hdB hdE p hp
  have Hlu := HK c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    (liftT hTK ((le_max_right _ _).trans (le_max_right _ _)))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hdomB hdomE hdB hdE p hp
  have Hg := HG c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hdomB hdomE hdB hdE p hp
  have Hex := HE c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hdomB hdomE hdB hdE p hp
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  have hUp := abs_pos.mpr huP.ne
  have hVp := abs_pos.mpr hvP.ne
  have hUp1 : |p.1| ≤ 1 := by rw [abs_of_neg huP]; linarith only [hpR.1,hu1]
  let X := |p.1/p.2|
  have hX : 1 ≤ X := by
    dsimp [X]
    rw [abs_div,le_div_iff₀ hVp,one_mul,abs_of_neg huP,abs_of_neg hvP]
    exact neg_le_neg hpR.2.2.1
  have hX0 := zero_lt_one.trans_le hX
  have hlog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hP : ∀ q ∈ D, 0 < partialV D S.radius q :=
    fun q hq => lt_of_lt_of_le (by norm_num) (Hbg q hq).2.2.2.2.2.2.1
  have hPE : ∀ q ∈ D, 0 < partialV D S.radiusEps q :=
    fun q hq => lt_of_lt_of_le (by norm_num) (Hm q hq).2.2.1.1
  let g := fun q => S.OmegaSq q/partialV D S.radius q
  have eG : EqOn g gb D := by
    intro q hq
    dsimp [g,gb]
    rw [Model2.partialV_subset hsub hsE.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))]
  have hKcoeff : curveCoeffEps c L 0/4 = (4:ℝ)^(zC c-1)*|L|^(1/c^2) := by
    unfold curveCoeffEps zEps zC cEps
    simp only [sub_zero,one_mul]
    change (4:ℝ)^(-2-1/(2*c^2))*|L|^(1/c^2)/4 =
      (4:ℝ)^(-2-1/(2*c^2)-1)*|L|^(1/c^2)
    rw [Real.rpow_sub_one (by norm_num : (4:ℝ) ≠ 0) (-2-1/(2*c^2))]
    ring
  have hdomB' := hdomB.trans (congrArg (fun x => regionK (c^2) x uIn) hKcoeff)
  have HBg := HF c hc uIn hu.2 hcut S.OmegaSq S.radius S.phi (hdomB' ▸ S.solution) (hdomB' ▸ hdB)
  rw [← hdomB'] at HBg
  obtain ⟨hf0,hfU,hfV,hfUV,hfUU⟩ := HBg p (hsub hp)
  let Xi := fun q => Real.log (ge q)-Real.log (g q)
  let Xib := fun q => Real.log (ge q)-Real.log (gb q)
  have eXi : EqOn Xi Xib D := fun q hq =>
    congrArg (fun z => Real.log (ge q)-Real.log z) (eG hq)
  have eDiff : EqOn (fun q => ge q-g q) (fun q => ge q-gb q) D := fun q hq =>
    congrArg (fun z => ge q-z) (eG hq)
  have hgbFull : ContDiffOn ℝ 3 gb S.domain := by
    have hK : 0 < curveCoeffEps c L 0/4 :=
      div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
    have Hreg := rr63E_backgroundGammaRegularity hK hL.le (hdomB ▸ S.solution) (hdomB ▸ hdB)
    dsimp only [gb]
    rw [hdomB]
    exact Hreg.1
  have hG3 : ContDiffOn ℝ 3 g D := hs.2.2.1.div
    (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1) (fun q hq => (hP q hq).ne')
  have hGE3 : ContDiffOn ℝ 3 ge D := hsE.2.2.1.div
    (contDiffOn_partialV (n := 3) hsE.2.2.2.1 hsE.2.1) (fun q hq => (hPE q hq).ne')
  have egScaled := background_scaledIncomingJets_restrict hsub S.solution.2.1 hsE.2.1 hgbFull 1
  simp only [one_mul] at egScaled
  have egU : EqOn (partialU D g) (partialU S.domain gb) D := fun q hq =>
    (partialU_congr eG hq).trans (egScaled.1 hq)
  have egV : EqOn (partialV D g) (partialV S.domain gb) D := fun q hq =>
    (partialV_congr eG hq).trans (egScaled.2.1 hq)
  have egUV : partialU D (partialV D g) p = partialU S.domain (partialV S.domain gb) p :=
    (partialU_congr (fun _ hq => partialV_congr eG hq) hp).trans (egScaled.2.2.1 hp)
  have egUU : partialU D (partialU D g) p = partialU S.domain (partialU S.domain gb) p :=
    (partialU_congr (fun _ hq => partialU_congr eG hq) hp).trans (egScaled.2.2.2.1 hp)
  have hr := (Hbg p hp).2.2.2.2.1
  have hrU := (Hbg p hp).2.2.2.2.2.1
  have hgeR := (Hm p hp).2.1
  rw [← abs_of_nonneg (hdE.1 p hp).1] at hgeR
  obtain ⟨hWuu,hWuv,hWrr,_,hWrlog⟩ := HW c hc uIn hu1 eps ⟨he.1,h16⟩ p hpR (S.radius p) hr hrU
  have hGPos : 0 < g p := div_pos (hs.2.2.2.2.2.1 p hp) (hP p hp)
  have hGEPos : 0 < ge p := div_pos (hsE.2.2.2.2.2.1 p hp) (hPE p hp)
  have hxExp : Real.exp (Xi p) ≤ E := by
    rw [eXi hp]
    exact Hex.1
  have hxDiff : |Real.exp (Xi p)-1| ≤ E*eps*(1+Real.log X) := by
    rw [eXi hp]
    exact Hex.2.1
  have hxV : |partialV D Xi p| ≤ E*eps/|p.2| := by
    rw [partialV_congr eXi hp]
    exact Hex.2.2
  have hdg : ge p-g p = g p*(Real.exp (Xi p)-1) := by
    dsimp only [Xi]
    rw [Real.exp_sub,Real.exp_log hGEPos,Real.exp_log hGPos]
    field_simp [hGPos.ne']
  have hdg' : |ge p-g p| ≤ (F*E)*eps*X^(c^2)*(1+Real.log X) := by
    rw [hdg,abs_mul]
    have h0 : |g p| ≤ F*X^(c^2) := by rwa [eG hp]
    exact (mul_le_mul h0 hxDiff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hg0 : |g p| ≤ B*X^(c^2) := by rw [eG hp]; exact hf0.trans (by gcongr)
  have huG : |partialU D g p| ≤ B*X^(c^2)/|p.1| := by
    rw [egU hp]; exact hfU.trans (by gcongr)
  have hvG : |partialV D g p| ≤ B*X^(c^2)/|p.2| := by
    rw [egV hp]; exact hfV.trans (by gcongr)
  have huvG : |partialU D (partialV D g) p| ≤ B*X^(c^2)/(|p.1| *|p.2|) := by
    rw [egUV]; exact hfUV.trans (by gcongr)
  have huuG : |partialU D (partialU D g) p| ≤ B*X^(c^2)/|p.1|^2*(1+Real.log X) := by
    rw [egUU]; exact hfUU.trans (by gcongr)
  have hdiffV : |partialV D ge p-partialV D g p| ≤
      G*theta⁻¹*eps*|p.2|⁻¹*X^(c^2+4*theta) := by
    have He := Hg.2
    rw [← partialV_congr eDiff hp,partialV_sub (hsE.2.1 p hp)
      (hGE3.differentiableOn (by norm_num) p hp) (hG3.differentiableOn (by norm_num) p hp)] at He
    exact He
  have hdiff : |ge p-g p| ≤ G*theta⁻¹*eps*X^(c^2+4*theta) := by
    rw [eG hp]
    exact Hg.1
  have hdr : |S.radiusEps p-S.radius p| ≤ R*eps*(S.radius p)^2*|p.1| := Hr.2.2.2.2
  have hdrU := Hr.2.2.2.1
  have hdrV := Hr.2.2.1
  change |partialU D (radiusDifference S.radius S.radiusEps) p| ≤ _ at hdrU
  change |partialV D (radiusDifference S.radius S.radiusEps) p| ≤
    R*eps*(S.radius p)^2*X^(c^2+theta) at hdrV
  unfold radiusDifference at hdrU hdrV
  rw [partialU_sub (hsE.2.1 p hp)
    (hsE.2.2.2.1.differentiableOn (by norm_num) p hp)
    (hs.2.2.2.1.differentiableOn (by norm_num) p hp)] at hdrU
  rw [partialV_sub (hsE.2.1 p hp)
    (hsE.2.2.2.1.differentiableOn (by norm_num) p hp)
    (hs.2.2.2.1.differentiableOn (by norm_num) p hp),Real.rpow_add hX0] at hdrV
  have hrv := (Hm p hp).2.2.1
  have hru := (Hm p hp).2.2.2.1
  have hrv' : |partialV D S.radiusEps p| ≤ B := by
    rw [abs_of_pos (hPE p hp)]
    exact hrv.2.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hB1)
  have hru' : |partialU D S.radiusEps p| ≤ B := by
    rw [abs_of_nonpos (by linarith only [hru.1] : partialU D S.radiusEps p ≤ 0)]
    exact hru.2.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hB1)
  have hLuv : |partialU D (partialV D (fun q => Real.log (S.OmegaEpsSq q)-Real.log (S.OmegaSq q))) p| ≤
      B*(eps/theta)/(|p.1| *|p.2|)*X^theta :=
    Hl.trans ((by gcongr : Q*eps*theta⁻¹/(|p.1| *|p.2|)*X^theta ≤
      B*eps*theta⁻¹/(|p.1| *|p.2|)*X^theta).trans_eq (by rw [div_eq_mul_inv eps]; ring))
  have hLuu : |partialU D (partialU D (fun q => Real.log (S.OmegaEpsSq q)-Real.log (S.OmegaSq q))) p| ≤
      B*eps/|p.1|^2*(theta⁻¹^2*X^theta) :=
    Hll.trans ((by gcongr : J*eps*theta⁻¹^2/|p.1|^2*X^theta ≤
      B*eps*theta⁻¹^2/|p.1|^2*X^theta).trans_eq (by ring))
  have hdiffV' : |partialV D ge p-partialV D g p| ≤ B*(eps/theta)*X^(c^2)/|p.2| *X^(4*theta) := by
    rw [Real.rpow_add hX0] at hdiffV
    exact hdiffV.trans ((by gcongr : G*theta⁻¹*eps*|p.2|⁻¹*(X^(c^2)*X^(4*theta)) ≤
      B*theta⁻¹*eps*|p.2|⁻¹*(X^(c^2)*X^(4*theta))).trans_eq
      (by simp only [X,div_eq_mul_inv]; ring))
  have hdiff' : |ge p-g p| ≤ B*(eps/theta)*X^(c^2)*X^(4*theta) := by
    rw [Real.rpow_add hX0] at hdiff
    exact hdiff.trans ((by gcongr : G*theta⁻¹*eps*(X^(c^2)*X^(4*theta)) ≤
      B*theta⁻¹*eps*(X^(c^2)*X^(4*theta))).trans_eq (by rw [div_eq_mul_inv eps]; ring))
  have hdrV' : |partialV D S.radiusEps p-partialV D S.radius p| ≤
      B*eps*(S.radius p)^2*X^(c^2)*X^theta :=
    hdrV.trans ((by gcongr : R*eps*(S.radius p)^2*(X^(c^2)*X^theta) ≤
      B*eps*(S.radius p)^2*(X^(c^2)*X^theta)).trans_eq (by ring))
  obtain ⟨huDiff,huvDiff,huuDiff⟩ := H hs hsE hclosure hP hPE hp hUp hUp1 hVp hX he0 he1 ht0 ht1
    hr hrU hgeR hLB (hWrlog.trans hWB) (hWuu.trans hWB) (hWuv.trans hWB) (hWrr.trans hWB)
    (Hlu.trans (by gcongr)) hLuv hLuu hg0 huG hvG huvG huuG (hxExp.trans hEB)
    (hxDiff.trans (by gcongr)) (hxV.trans (by gcongr)) (hdg'.trans (by gcongr)) hdiff' hdiffV'
    hru' hrv' (hdr.trans (by gcongr)) (hdrU.trans (by gcongr)) hdrV'
  exact ⟨(partialU_congr eDiff hp) ▸ huDiff,
    (partialU_congr (fun _ hq => partialV_congr eDiff hq) hp) ▸ huvDiff,
    (partialU_congr (fun _ hq => partialU_congr eDiff hq) hp) ▸ huuDiff⟩

end CriticalCollapse.RiEps
