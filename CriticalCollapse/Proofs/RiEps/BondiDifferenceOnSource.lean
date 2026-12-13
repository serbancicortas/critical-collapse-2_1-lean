module

public import CriticalCollapse.Proofs.RiEps.BondiExactSource
public import CriticalCollapse.Proofs.RiEps.GammaSourceClosed
public import CriticalCollapse.Proofs.RiEps.DifferenceLapseSource
public import CriticalCollapse.Proofs.RiEps.OrderOne
public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull NCData GammaCe Ri211 Elem Rrx294 RrChainB

/-- Graph node RIE-B01 (RIEPS-CLOSE §5.4): six paired Bondi
differences on the actual Region I images. The differential conversions
are performed on the two charts of a prescribed solution pair. -/
theorem rieB01_source {n : ℕ} {Lambda theta : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData
        (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda,
      S.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c Lambda eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps))
        S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radius
      let chartE := Gt36.bondiMap S.radiusEps
      let BD := chart '' D
      let BE := chartE '' D
      let inv := Function.invFunOn chart D
      let invE := Function.invFunOn chartE D
      let phiB := fun q => S.phi (inv q)
      let phiBE := fun q => S.phiEps (invE q)
      let gB := fun q => S.OmegaSq (inv q)/partialV D S.radius (inv q)
      let gBE := fun q => S.OmegaEpsSq (invE q)/partialV D S.radiusEps (invE q)
      let barB := fun q => -2*partialU D S.radius (inv q)
      let barBE := fun q => -2*partialU D S.radiusEps (invE q)
      let delta := 1+(c^2*(c^2+1))/(2*c^2)-c^2*(c^2+1)
      ∀ p ∈ D,
        |gBE (chartE p)-gB (chart p)| ≤ C*eps*|p.1/p.2|^(c^2+4*theta) ∧
        |partialV BE gBE (chartE p)-partialV BD gB (chart p)| ≤
          C*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta) ∧
        |barBE (chartE p)-barB (chart p)| ≤ C*eps*S.radius p*|p.1|^(1-4*theta) ∧
        |partialV BE barBE (chartE p)-partialV BD barB (chart p)| ≤
          C*eps*S.radius p*|p.1/p.2|^(c^2+4*theta) ∧
        |partialV BE phiBE (chartE p)-(1-eps)*partialV BD phiB (chart p)| ≤
          C*eps*S.radius p*|p.1/p.2|^(c^2+1/2+4*theta) ∧
        |BondiConv2.bondiN BE (barBE (chartE p)) phiBE (chartE p)-
          (1-eps)*BondiConv2.bondiN BD (barB (chart p)) phiB (chart p)| ≤
          C*eps*|p.1|^(delta-4*theta) := by
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hLambda
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rr63C_sourceContract hn hLambda ht
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,HJ⟩ := rr63Db_sourceContract hn hLambda ht
  obtain ⟨M,_hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hLambda ht
  obtain ⟨UI,hUI,eI,heI,I,hI,C2,hC2,HI⟩ := rr63Dc2I2_uniformSourceContract hn hLambda ht
  obtain ⟨G,hG,UG,hUG,eG,heG,HG⟩ := rieG01_source hn hLambda ht
  obtain ⟨Y,hY,UY,hUY,_,HY⟩ := rr63E_backgroundGammaBounds hn hLambda
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hLambda
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hLambda
  let s := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < s ∧ s < 1 := by
    dsimp only [s]
    exact ⟨div_pos (by linarith only [hnR]) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hgap : 0 < 2-s*(s+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hs.2) (show 0 < s+2 by positivity [hs.1])]
  obtain ⟨UT,hUT,HT⟩ := LocRi191.improveA3_small_rpow C2 (2-s*(s+1)) hC2.le hgap
  let U := min (min UA UR) (min (min UJ UM) (min (min UI UG) (min (min UY UO) UT)))
  let eP := 1/(16*(1+|Real.log (|Lambda|)/Real.log 4|))
  let e := min (min eR eJ) (min (min eM eI) (min eG (min (1/16:ℝ) eP)))
  let B := 1+A+R+J+I+G+Y+Y^2+W
  let C := 64*(1+|Lambda|)*(1+B)^3*theta⁻¹
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hA0,hR,hJ,hI,hG,hY0,sq_nonneg Y,hW]
  have he16' : e ≤ 1/16 := by simp [e,min_le_iff]
  have heP' : e ≤ eP := by simp [e,min_le_iff]
  refine ⟨C,by dsimp [C]; positivity [ht.1,zero_lt_one.trans_le hB],U,
    lt_min (lt_min hUA hUR) (lt_min (lt_min hUJ hUM) (lt_min (lt_min hUI hUG) (lt_min (lt_min hUY hUO.1) hUT))),
    e,⟨lt_min (lt_min heR heJ) (lt_min (lt_min heM heI) (lt_min heG.1
      (lt_min (by norm_num) (by dsimp [eP]; positivity)))),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D chart chartE BD BE inv invE
    phiB phiBE gB gBE barB barBE delta p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hUA' : U ≤ UA := by simp [U,min_le_iff]
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hUA'.trans hUA1]
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) := by
    have H := HT |uIn| ⟨abs_nonneg _,hcut.trans (by simp [U,min_le_iff])⟩
    rw [hc]
    change |uIn|^(2-s*(s+1)) ≤ _
    apply (le_div_iff₀ (show 0 < 2*C2 by positivity)).2
    nlinarith only [H]
  have h16 := (he.2.trans_le ((min_le_left _ _).trans he16')).le
  have he0 := he.1.le
  have he1 : eps ≤ 1 := h16.trans (by norm_num)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have htheta : theta ≤ (1-c^2)/20 := ht.2.trans_eq (by rw [hc]; field_simp; ring)
  have ht1 : theta ≤ 1 := htheta.trans (by nlinarith only [sq_nonneg c])
  have htInv : 0 ≤ theta⁻¹ := inv_nonneg.mpr ht.1.le
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he0 h16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hDE,hDB]
    exact RrChainA.rrP_enlargedRegionInclusion hLambda hc0 hc1 he.1 h16 hu1
      (he.2.trans_le ((min_le_left _ _).trans heP')).le
  have hsE := S.solutionEps
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hb := HA U e hUA' he16' heP' c hc uIn hu eps he S hDB hDE hdB
  have hrC := HR c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hdJ := HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hm := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE
  have hi := HI c hc uIn (liftU (by simp [U,min_le_iff])) hsmall eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE p hp
  have hg := HG c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  obtain ⟨hyReg,hyPos,hy⟩ := HY c uIn hc hu.2 (hcut.trans (by simp [U,min_le_iff]))
    S.OmegaSq S.radius S.phi (hDB ▸ S.solution) (hDB ▸ hdB)
  rw [← hDB] at hyReg hyPos hy
  have hpR : p ∈ regionIEps uIn (uEps eps) c Lambda eps := hDE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c Lambda eps p.1 hLambda hce huP)
  let Up := |p.1|
  let V := |p.2|
  let X := |p.1/p.2|
  let a := c^2+theta
  have huP0 : 0 < Up := abs_pos.mpr huP.ne
  have huP1 : Up ≤ 1 := by dsimp [Up]; rw [abs_of_neg huP]; linarith only [hpR.1,hu1]
  have hvP0 : 0 < V := abs_pos.mpr hvP.ne
  have hsim : X = Up/V := abs_div _ _
  have hX : 1 ≤ X := by
    rw [hsim, le_div_iff₀ hvP0,one_mul]
    dsimp [Up,V]
    rw [abs_of_neg huP,abs_of_neg hvP]
    exact neg_le_neg hpR.2.2.1
  have ha : a < 1 := by dsimp [a]; linarith only [htheta,hc1]
  have hpow : 0 ≤ 2-a*(a+1) := by
    have ha0 : 0 ≤ a := by dsimp [a]; positivity [ht.1]
    nlinarith only [ha,mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ a+2 by positivity)]
  obtain ⟨_,haV,_,_,hr,hrU,hpl,_,_,_,_,_,_⟩ := hb p hp
  have hscale := HW c eps uIn a hc (le_add_of_nonneg_right ht.1.le) ha.le he.1 h16 hu1
    p hpR (S.radius p) hr hrU
  have hscale' : S.radius p^2*X^a ≤ W := hscale.trans (mul_le_of_le_one_right hW.le
    (Real.rpow_le_one (abs_nonneg _) (hcut.trans (hUA'.trans hUA1)) hpow))
  have hPos : ∀ q ∈ D, 0 < partialV D S.radius q :=
    fun q hq => lt_of_lt_of_le (by norm_num) (hb q hq).2.2.2.2.2.2.1
  have hPosE : ∀ q ∈ D, 0 < partialV D S.radiusEps q :=
    fun q hq => lt_of_lt_of_le (by norm_num) (hm q hq).2.2.1.1
  obtain ⟨hcompact,hsections⟩ := epsilonRegion_compact_slices uIn (uEps eps) c Lambda eps
  have hclosure : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hDE]
    exact (HO c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE he16')).2.2
  rw [← hDE] at hcompact hsections
  obtain ⟨_,hBg,hBar,hPhi,hN,hBgv,hBarv⟩ :=
    (bondiFields_first_of_solution (LocRi191.gtContU_solution_two hs) hcompact hclosure hsections hPos).2.2.2.2.2 p hp
  obtain ⟨_,hEg,hBarE,hPhiE,hNE,hEgv,hBarEv⟩ :=
    (bondiFields_first_of_solution (LocRi191.gtContU_solution_two hsE) hcompact hclosure hsections hPosE).2.2.2.2.2 p hp
  let gb := fun q => S.OmegaSq q/partialV D S.radius q
  let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
  let gy := fun q => S.OmegaSq q/partialV S.domain S.radius q
  have hEq : EqOn gb gy D := by
    intro q hq
    dsimp [gb,gy]
    rw [Model2.partialV_subset hsub hsE.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))]
  have hEqD : EqOn (fun q => ge q-gb q) (fun q => ge q-gy q) D :=
    fun q hq => congrArg (fun z => ge q-z) (hEq hq)
  have hgbReg : ContDiffOn ℝ 3 gb D := hs.2.2.1.div
    (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1) (fun q hq => (hPos q hq).ne')
  have hgeReg : ContDiffOn ℝ 3 ge D := hsE.2.2.1.div
    (contDiffOn_partialV (n := 3) hsE.2.2.2.1 hsE.2.1) (fun q hq => (hPosE q hq).ne')
  have Hg0 : |gb p| ≤ Y*X^(c^2) := by rw [hEq hp]; exact (hy p (hsub hp)).1
  have Hgv : |partialV D gb p| ≤ Y^2*V⁻¹*X^(c^2) := by
    rw [partialV_congr hEq hp, Model2.partialV_subset hsub hsE.2.1 hp
      (hyReg.differentiableOn (by norm_num) p (hsub hp))]
    change |partialV S.domain gy p| ≤ _
    have hyP : 0 < gy p := hyPos p (hsub hp)
    have H := (hy p (hsub hp)).2.2
    change |partialV S.domain (fun q => Real.log (gy q)) p| ≤ Y/V at H
    rw [GT03.partialV_log (S.solution.2.1 p (hsub hp))
      (hyReg.differentiableOn (by norm_num) p (hsub hp)) hyP.ne',
      abs_mul, abs_of_pos (inv_pos.mpr hyP)] at H
    have H0 : |gy p| ≤ Y*X^(c^2) := (hy p (hsub hp)).1
    calc
      _ = gy p*(gy p)⁻¹*|partialV S.domain gy p| := by field_simp
      _ = |gy p| *((gy p)⁻¹*|partialV S.domain gy p|) := by rw [abs_of_pos hyP]; ring
      _ ≤ (Y*X^(c^2))*(Y/V) := by gcongr
      _ = _ := by ring
  have HgDiff : |ge p-gb p| ≤ G*theta⁻¹*eps*X^(c^2+4*theta) := by
    rw [hEq hp]
    exact hg.1
  have HgvDiff : |partialV D ge p-partialV D gb p| ≤
      G*theta⁻¹*eps*V⁻¹*X^(c^2+4*theta) := by
    rw [← partialV_sub (hsE.2.1 p hp) (hgeReg.differentiableOn (by norm_num) p hp)
      (hgbReg.differentiableOn (by norm_num) p hp), partialV_congr hEqD hp]
    exact hg.2
  let dr := radiusDifference S.radius S.radiusEps
  have hDrV : partialV D dr p = partialV D S.radiusEps p-partialV D S.radius p :=
    partialV_sub (hsE.2.1 p hp) (hsE.2.2.2.1.differentiableOn (by norm_num) p hp)
      (hs.2.2.2.1.differentiableOn (by norm_num) p hp)
  have hDrU : partialU D dr p = partialU D S.radiusEps p-partialU D S.radius p :=
    partialU_sub (hsE.2.1 p hp) (hsE.2.2.2.1.differentiableOn (by norm_num) p hp)
      (hs.2.2.2.1.differentiableOn (by norm_num) p hp)
  obtain ⟨hpu,hpv,_,_⟩ := scalarDifference_lapse_jets hsE.2.1
    hs.2.2.2.2.1 hsE.2.2.2.2.1 (eps := eps) hp
  have haV' : |partialV D S.phi p| ≤ A*Up^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) := by
    rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at haV
    exact haV.trans_eq (by ring)
  have hvDiff := hi.2.2.1
  have hz :
      |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) =
        Up^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)*X^a := by
    rw [hsim,Real.div_rpow huP0.le hvP0.le]
    rw [show Up^a/V^a = Up^a*V^(-a) by rw [Real.rpow_neg hvP0.le]; rfl]
    change Up^(c^2-1/2+theta)*V^(-c^2-1/2-theta) = _
    rw [show c^2-1/2+theta = -(1:ℝ)/2+a by dsimp [a]; ring,
      show -c^2-1/2-theta = -(1:ℝ)/2+(-a) by dsimp [a]; ring,
      Real.rpow_add huP0,Real.rpow_add hvP0]
    ring
  change |partialV D (scalarDifference S.phi S.phiEps eps) p| ≤
    I*eps*theta⁻¹*S.radius p^2*(|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) at hvDiff
  rw [hz,hpv] at hvDiff
  have huDiff := hdJ.2.1
  change |partialU D (scalarDifference S.phi S.phiEps eps) p| ≤ J*eps*Up^(delta-4*theta) at huDiff
  rw [hpu] at huDiff
  have hpDiff : |partialV D dr p| ≤ R*eps*S.radius p^2*X^a := hrC.2.2.1
  have hqDiff : |partialU D dr p| ≤ R*eps*S.radius p*Up := hrC.2.2.2.1
  have hrDiff : |S.radiusEps p-S.radius p| ≤ R*eps*S.radius p^2*Up := hrC.2.2.2.2
  rw [hDrV] at hpDiff
  rw [hDrU] at hqDiff
  have hRe : |S.radiusEps p| ≤ 3*S.radius p := by
    rw [abs_of_nonneg (hdE.1 p hp).1]
    exact (hm p hp).2.1
  have hcoef : A ≤ B ∧ R ≤ B ∧ J ≤ B ∧ I ≤ B ∧ G ≤ B ∧ Y ≤ B ∧ Y^2 ≤ B ∧ W ≤ B := by
    dsimp only [B]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [hA0,hR,hJ,hI,hG,hY0,sq_nonneg Y,hW]
  obtain ⟨hBA,hBR,hBJ,hBI,hBG,hBY,hBY2,hBW⟩ := hcoef
  change gB (chart p) = gb p at hBg
  change barB (chart p) = -2*partialU D S.radius p at hBar
  change partialV BD phiB (chart p) = partialV D S.phi p/partialV D S.radius p at hPhi
  change BondiConv2.bondiN BD (barB (chart p)) phiB (chart p) = partialU D S.phi p at hN
  change partialV BD gB (chart p) = partialV D gb p/partialV D S.radius p at hBgv
  change partialV BD barB (chart p) = -Lambda*gb p*S.radius p at hBarv
  change gBE (chartE p) = ge p at hEg
  change barBE (chartE p) = -2*partialU D S.radiusEps p at hBarE
  change partialV BE phiBE (chartE p) = partialV D S.phiEps p/partialV D S.radiusEps p at hPhiE
  change BondiConv2.bondiN BE (barBE (chartE p)) phiBE (chartE p) = partialU D S.phiEps p at hNE
  change partialV BE gBE (chartE p) = partialV D ge p/partialV D S.radiusEps p at hEgv
  change partialV BE barBE (chartE p) = -Lambda*ge p*S.radiusEps p at hBarEv
  rw [hN,hNE,hBg,hBar,hPhi,hBgv,hBarv,hEg,hBarE,hPhiE,hEgv,hBarEv]
  refine bondiOrderOneDifferences_algebra (s := c^2) (delta := delta) hB Lambda ((by norm_num : (1:ℝ)/4 ≤ 1/2).trans hpl)
    (hm p hp).2.2.1.1 hr hrU hRe huP0 huP1 hvP0 hX hsim ht.1 ht1 he0 he1
    (hscale'.trans hBW) (Hg0.trans ?_) (Hgv.trans ?_) (HgDiff.trans ?_) (HgvDiff.trans ?_)
    (hpDiff.trans ?_) (hqDiff.trans ?_) (hrDiff.trans ?_) (haV'.trans ?_) (hvDiff.trans ?_)
    (huDiff.trans ?_)
  · gcongr
  · calc
      _ = Y^2*V⁻¹*X^(c^2) := rfl
      _ ≤ _ := by gcongr
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · gcongr
  · calc
      _ = I*eps*theta⁻¹*S.radius p^2*Up^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)*X^a := by ring
      _ ≤ _ := by gcongr
  · gcongr

end CriticalCollapse.RiEps
