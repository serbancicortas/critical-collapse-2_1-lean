module

public import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences
public import CriticalCollapse.Proofs.RrChainB.ConstructedContracts
public import CriticalCollapse.Proofs.RrChainB.CurveConstructedContract
public import CriticalCollapse.Proofs.RrChainB.CurveDevelopmentAgreement
public import CriticalCollapse.Proofs.O2Chain.BoundarySource
public import CriticalCollapse.Proofs.Loc4b.D1Sol

@[expose] public section
namespace CriticalCollapse.FrontierRIE

open Set DoubleNull NCData GammaCe Ri211 RiEps Elem Rrx294 RrChainA RrChainB O2Chain

/-- Graph node O2-RI-L1 (RR-O2 §3.4): the scalar row at the
perturbed parameter gives the product weight on the matching curve. -/
private theorem curveScalarWeight {X Y ce f A : ℝ} (hX : 0 < X) (hX1 : X ≤ 1)
    (hY : 0 < Y) (hYX : Y ≤ X) (hc : ce^2 ≤ 1) (hA : 0 ≤ A)
    (hf : |f-ce/(Y+Real.sqrt (X*Y))| ≤ A*X^(1-ce^2*(ce^2+1))) :
    |f| ≤ (A+1)*X^(-(1/2):ℝ)*Y^(-(1/2):ℝ) := by
  have hs := Real.sqrt_pos.2 (mul_pos hX hY)
  have hsX := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hYX hX.le)
  rw [Real.sqrt_mul_self hX.le] at hsX
  have hsW : 1/Real.sqrt (X*Y) = X^(-(1/2):ℝ)*Y^(-(1/2):ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.mul_rpow hX.le hY.le,one_div,mul_inv]
    congr 1 <;> rw [Real.rpow_neg (by positivity)]
  have hc1 : |ce| ≤ 1 := by
    have h := sq_abs ce
    nlinarith only [hc,h,abs_nonneg ce]
  have hExp : (-1:ℝ) ≤ 1-ce^2*(ce^2+1) := by
    have h := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ ce^2+2 by positivity)
    nlinarith only [h]
  have he := Real.rpow_le_rpow_of_exponent_ge hX hX1 hExp
  rw [Real.rpow_neg_one] at he
  have he' : X^(1-ce^2*(ce^2+1)) ≤ 1/Real.sqrt (X*Y) :=
    he.trans (by rw [one_div]; exact (inv_le_inv₀ hX hs).2 hsX)
  have hlead : |ce/(Y+Real.sqrt (X*Y))| ≤ 1/Real.sqrt (X*Y) := by
    rw [abs_div,abs_of_pos (add_pos hY hs)]
    exact div_le_div₀ zero_le_one hc1 hs (le_add_of_nonneg_left hY.le)
  calc
    |f| ≤ |f-ce/(Y+Real.sqrt (X*Y))| + |ce/(Y+Real.sqrt (X*Y))| := by
      simpa only [sub_add_cancel] using abs_add_le (f-ce/(Y+Real.sqrt (X*Y))) (ce/(Y+Real.sqrt (X*Y)))
    _ ≤ A*(1/Real.sqrt (X*Y)) + 1/Real.sqrt (X*Y) :=
      add_le_add (hf.trans (mul_le_mul_of_nonneg_left he' hA)) hlead
    _ = _ := by rw [mul_assoc,← hsW]; ring

/-- Graph node O2-RI-L1 (RR-O2 §3.4): on the prescribed matching
boundary the logarithmic lapse difference has a summable outgoing
derivative. Its integrated radius error is cubic. The bounds hold for
the boundary of every first-strip bootstrap subdomain containing it. -/
theorem o2RiL1 {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    let q := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let alpha := q*(q+1)
    ∀ eta ∈ Ioc (0:ℝ) ((2-alpha)/40),
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ uO2 > 0, ∃ epsO2 > 0,
    ∀ c : ℝ, c^2 = q →
    ∀ uIn ∈ Ico (-uO2) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min epsO2 (eps1 uIn)),
    ∃ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn ∧
      S.domainEps = regionIEps uIn (uEps eps) c L eps ∧
      EqOn S.OmegaSq (MiscBGB.bgSourceLapse hn hL uIn) S.domain ∧
      EqOn S.radius (MiscBGB.bgSourceRadius hn hL uIn) S.domain ∧
      EqOn S.phi (fun p => (c/b0c n)*MiscBGB.bgSourceScalar hn hL uIn p) S.domain ∧
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps ∧
      let D := S.domainEps
      let dl := logarithmicGammaDifference
        (Model2.renormLapse S.domain S.OmegaSq S.radius)
        (Model2.renormLapse D S.OmegaEpsSq S.radiusEps) eps
      ∀ S' : Set (ℝ × ℝ), S' ⊆ firstStrip c L uIn eps →
      (∀ u ∈ Icc uIn (uEps eps), (u,vCurveEps c L eps u) ∈ S') →
      ∀ u ∈ Icc uIn (uEps eps),
        let v := vCurveEps c L eps u
        |partialV D dl (u,v)| ≤ C*eps*|u|^(2-alpha-8*theta)*|v|⁻¹ := by
  intro q alpha eta heta theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hqEq : q = 1-1/(2*(n:ℝ)) := by dsimp only [q]; field_simp
  have hq0 : 0 < q := div_pos (by linarith only [hnR]) (by positivity)
  have hq1 : q < 1 := by
    rw [hqEq]
    have : 0 < 1/(2*(n:ℝ)) := by positivity
    linarith
  have hAlpha0 : 0 ≤ alpha := by dsimp [alpha]; positivity
  have heta1 : eta ∈ Ioc (0:ℝ) 1 := ⟨heta.1,by linarith only [heta.2,hAlpha0]⟩
  have hTheta : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta1.2 (by positivity)⟩
  obtain ⟨UD,hUD,eD,heD,CD,hCD,HD⟩ := FrontierRR.rr63D_constructedSourceContract hn hL heta1
  obtain ⟨CC,hCC,UC,hUC,eC,heC,HC⟩ := rr63C_constructedSourceContract hn hL hTheta
  obtain ⟨A,hA,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,HA⟩ := rr64A_constructedSourceContract hn hL
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,UA,hUA,eA,heA,HAA⟩ := HA eta heta1
  obtain ⟨B,hB,UB,hUB,hUB1,HB⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  let c₀ := Real.sqrt q
  have hc₀ : c₀^2 = q := Real.sq_sqrt hq0.le
  let N := 2*(n:ℝ)
  let σ := (4*(A+1))⁻¹
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let W := B+CC+CD+A+1
  have hW : 0 ≤ W := by dsimp [W]; positivity [show 0 ≤ B by linarith]
  have hBW : B ≤ W := by dsimp [W]; linarith
  have hCW : CC ≤ W := by dsimp [W]; linarith
  have hDW : CD ≤ W := by dsimp [W]; linarith
  have hAW : A+1 ≤ W := by dsimp [W]; linarith
  obtain ⟨UL,hUL,C,hC,HL⟩ :=
    o2RiL1_boundary_source n hn c₀ L eta W hL (hc₀.trans hqEq)
      (by simpa only [hc₀,alpha] using heta) hW
  let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps c₀ L 0)^(-4/7:ℝ)
  have hCutA : 0 < uA := by
    dsimp only [uA,curveCoeffEps]
    apply Real.rpow_pos_of_pos
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hL.ne) _))
  let U := min UD (min UC (min (min UA uA) (min UB (min UL (σ^N)))))
  let eP := 1/(16*(1+|Real.log |L|/Real.log 4|))
  let e := min eD (min eC (min eA (min (1/16) eP)))
  refine ⟨C,hC,U,lt_min hUD (lt_min hUC (lt_min (lt_min hUA hCutA)
    (lt_min hUB (lt_min hUL (Real.rpow_pos_of_pos hσ _))))),
    e,lt_min heD (lt_min heC (lt_min heA (lt_min (by norm_num) (by dsimp [eP]; positivity)))),?_⟩
  intro c hc uIn hu eps he
  have he0 : 0 ≤ eps := he.1.le
  have hUCuts : U ≤ UD ∧ U ≤ UC ∧ U ≤ min UA uA ∧ U ≤ UB ∧ U ≤ UL ∧ U ≤ σ^N := by
    simp [U,min_le_iff]
  obtain ⟨hUD',hUC',hUA',hUB',hUL',hUσ⟩ := hUCuts
  have heCuts : e ≤ eD ∧ e ≤ eC ∧ e ≤ eA ∧ e ≤ 1/16 ∧ e ≤ eP := by
    simp [e,min_le_iff]
  obtain ⟨heD',heC',heA',he16,heP⟩ := heCuts
  have liftU {T : ℝ} (h : U ≤ T) : uIn ∈ Ico (-T) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {T : ℝ} (h : e ≤ T) : eps ∈ Ioo 0 (min T (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min h le_rfl)⟩
  obtain ⟨S,hDB,hDE,hOB,hRB,hPB,hdB,hdE,_,_,_,hD⟩ :=
    HD c hc uIn (liftU hUD') eps (liftE heD')
  obtain ⟨T,hTB,hTE,_,hTR,hTP,_,hTC,hT⟩ :=
    HC c hc uIn (liftU hUC') eps (liftE heC')
  obtain ⟨_,M,hM⟩ := HAA uIn (liftU hUA')
  obtain ⟨Z,hZB,hZE,_,hZR,hZP,_,hZC,hZ,_⟩ := hM c hc eps (liftE heA')
  let D := S.domainEps
  have hDG : D = regionIEps uIn (uEps eps) c L eps := hDE
  have hsolE := S.solutionEps
  have hUDiff := hsolE.2.1
  have h16 := (he.2.trans_le (min_le_left _ _)).le.trans he16
  have heP' := (he.2.trans_le (min_le_left _ _)).le.trans heP
  have hu1 := (liftU (hUB'.trans hUB1)).1
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hDB,hDE]
    exact rrP_enlargedRegionInclusion hL hc0 hc1 he.1 h16 hu1 heP'
  have hsolB := Model2.isDoubleNullSolution_mono S.solution hsub hUDiff
  have hBk := HB U e hUB' he16 heP c hc uIn hu eps he S hDB hDE hdB
  have ha := uEps_neg he.1
  have haIn : uIn ≤ uEps eps := (show (uEps eps,uEps eps) ∈ regionIEps uIn (uEps eps) c L eps from hDE ▸ S.coneEps _ ⟨le_rfl,S.hab.le⟩).1
  have sameTraces {J : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L}
      (hJR : EqOn J.radius (MiscBGB.bgSourceRadius hn hL uIn) J.domain)
      (hJP : EqOn J.phi (fun p => (c/b0c n)*MiscBGB.bgSourceScalar hn hL uIn p) J.domain) :
      (∀ t ∈ Icc (uEps eps) (vCurveEps c L eps (uEps eps)),
        S.radiusEps (uEps eps,t) = J.radiusEps (uEps eps,t)) ∧
      (∀ t ∈ Icc (uEps eps) (vCurveEps c L eps (uEps eps)),
        S.phiEps (uEps eps,t) = J.phiEps (uEps eps,t)) := by
    constructor
    · intro t ht
      rw [S.radius_data t ht,J.radius_data t ht,hRB (S.cone t ht),hJR (J.cone t ht)]
    · intro t ht
      rw [S.scalar_data t ht,J.scalar_data t ht,hPB (S.cone t ht),hJP (J.cone t ht)]
  obtain ⟨hTRc,hTPc⟩ := sameTraces hTR hTP
  obtain ⟨hZRc,hZPc⟩ := sameTraces hZR hZP
  obtain ⟨_,hRT,_,_⟩ := rr64A_prescribedCurveAgreement hL ha haIn hDE hTE hdE hTC hTRc hTPc
  obtain ⟨_,hRZ,hPZ,_⟩ := rr64A_prescribedCurveAgreement hL ha haIn hDE hZE hdE hZC hZRc hZPc
  have hTD : T.domainEps = D := hTE.trans hDE.symm
  have hZD : Z.domainEps = D := hZE.trans hDE.symm
  have hRE : EqOn S.radiusEps T.radiusEps D := by simpa only [D,hDE] using hRT
  have hBR : EqOn S.radius T.radius D := by
    intro p hp
    rw [hRB (hsub hp),hTR (by rw [hTB,← hDB]; exact hsub hp)]
  have hDr : EqOn (radiusDifference S.radius S.radiusEps)
      (radiusDifference T.radius T.radiusEps) D :=
    fun p hp => by simp only [radiusDifference,hRE hp,hBR hp]
  have hCurve₀ : vCurve ((1-eps)*c₀) L = vCurveEps c L eps := by
    rw [Eps290.vCurveEps_eq_vCurve]
    funext u
    unfold vCurve
    have hsq : ((1-eps)*c₀)^2 = ((1-eps)*c)^2 := by rw [mul_pow,mul_pow,hc₀,hc]
    simp only [zC,alphaC,hsq,cEps]
  refine ⟨S,hDB,hDE,hOB,hRB,hPB,hdB,hdE,?_⟩
  intro _ _ S' _ _ u huCurve v
  let p : ℝ × ℝ := (u,v)
  have hu0 := huCurve.2.trans_lt ha
  have huA : u ∈ Ico (-UL) 0 := ⟨(liftU hUL').1.trans huCurve.1,hu0⟩
  have hε : eps ∈ Ioc (0:ℝ) (1/2:ℝ) := ⟨he.1,h16.trans (by norm_num)⟩
  have hcePow : (cEps c eps)^2 ≤ c^2 :=
    (rrP_parameterShifts hc0 hc1 he.1.le h16).2.2.2.2.1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he.1.le h16).2.2.2.1])
  have hv : v < 0 := vCurveEps_neg c L eps u hL hce hu0
  have hX : 0 < |u| := abs_pos.mpr hu0.ne
  have hXU : |u| ≤ U := by rw [abs_of_neg hu0]; linarith only [hu.1,huCurve.1]
  have hX1 : |u| ≤ 1 := hXU.trans (hUB'.trans hUB1)
  obtain ⟨hpG,_,_,_,hΦ,_,_,_,hRv,_,_,_,_,_⟩ := hZ.1 u huCurve
  have hp : p ∈ D := hDG.symm ▸ hpG
  have hYX : |v| ≤ |u| := by
    rw [abs_of_neg hv,abs_of_neg hu0]
    exact neg_le_neg hpG.2.2.1
  have hseg (t : ℝ) (ht : t ∈ Icc u v) : (u,t) ∈ D :=
    hDG.symm ▸ ⟨huCurve.1,huCurve.2,ht.1,ht.2⟩
  have hRZ' : EqOn S.radiusEps Z.radiusEps D := by simpa only [D,hDE] using hRZ
  have hPZ' : EqOn S.phiEps Z.phiEps D := by simpa only [D,hDE] using hPZ
  have hβ : N⁻¹ ≤ 2-(cEps c eps)^2*((cEps c eps)^2+1) := by
    have hDiff : N⁻¹ ≤ 1-(cEps c eps)^2 := by
      rw [hc] at hcePow
      rw [hqEq,one_div] at hcePow
      dsimp only [N]
      linarith
    nlinarith only [hDiff,mul_nonneg (sub_nonneg.mpr (hcePow.trans hc1.le))
      (show 0 ≤ (cEps c eps)^2+1 by positivity)]
  have hsmall : |u|^(2-(cEps c eps)^2*((cEps c eps)^2+1)) ≤ σ := by
    calc
      _ ≤ |u|^N⁻¹ := Real.rpow_le_rpow_of_exponent_ge hX hX1 hβ
      _ ≤ (σ^N)^N⁻¹ := Real.rpow_le_rpow hX.le (hXU.trans hUσ) (by positivity)
      _ = σ := by rw [← Real.rpow_mul hσ.le,mul_inv_cancel₀ (by dsimp [N]; positivity),Real.rpow_one]
  have hRvE : (1/4:ℝ) ≤ partialV D S.radiusEps p := by
    rw [DoubleNull.partialV_congr hRZ' hp,hDG]
    have hlow := (abs_le.mp hRv).1
    have hσA : A*σ ≤ 1/4 := by
      dsimp only [σ]
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity)).2 (by linarith)
    have h := mul_le_mul_of_nonneg_left hsmall hA.le
    linarith only [hlow,hσA,h]
  have hPhiE : |partialV D S.phiEps p| ≤ W*|u|^(-(1/2):ℝ)*|v|^(-(1/2):ℝ) := by
    rw [DoubleNull.partialV_congr hPZ' hp,hDG]
    exact (curveScalarWeight hX hX1 (abs_pos.mpr hv.ne) hYX (hcePow.trans hc1.le) hA.le hΦ).trans
      (by gcongr)
  have hPhiB : |partialV D S.phi p| ≤ W*|u|^(-(1/2):ℝ)*|v|^(-(1/2):ℝ) := by
    have h := (hBk p hp).2.1
    change |partialV D S.phi p| ≤ B*|u*v|^(-1/2:ℝ) at h
    rw [show (-1/2:ℝ) = -(1/2) by ring,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),← mul_assoc] at h
    exact h.trans (by gcongr)
  have hRd (t : ℝ) (ht : t ∈ Icc u v) :
      |partialV D S.radiusEps (u,t)-partialV D S.radius (u,t)| ≤
        W*eps*(S.radius (u,t))^2*|u/t|^(q+4*theta) := by
    have hpt := hseg t ht
    have htT : (u,t) ∈ T.domainEps := hTD.symm ▸ hpt
    have h := (hT (u,t) htT).2.2.1
    change |partialV T.domainEps (radiusDifference T.radius T.radiusEps) (u,t)| ≤
      CC*eps*(T.radius (u,t))^2*|u/t|^(c^2+theta) at h
    rw [hTD,← DoubleNull.partialV_congr hDr hpt,← hBR hpt,hc] at h
    have hSub := DoubleNull.partialV_sub (hUDiff _ hpt)
      (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ hpt)
      (hsolB.2.2.2.1.differentiableOn (by norm_num) _ hpt)
    change partialV D (radiusDifference S.radius S.radiusEps) (u,t) = _ at hSub
    rw [hSub] at h
    have ht0 := ht.2.trans_lt hv
    have hx : 1 ≤ |u/t| := by
      rw [abs_div,one_le_div (abs_pos.mpr ht0.ne),abs_of_neg ht0,abs_of_neg hu0]
      exact neg_le_neg ht.1
    have hCoeff := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCW he.1.le) (sq_nonneg (S.radius (u,t)))
    have hweight := Real.rpow_le_rpow_of_exponent_le hx
      (show q+theta ≤ q+4*theta by linarith only [hTheta.1])
    exact h.trans (mul_le_mul hCoeff hweight (by positivity)
      (mul_nonneg (mul_nonneg hW he.1.le) (sq_nonneg _)))
  have hδf := (hD p hp).2.2.2.2.2.2.2.2.1 rfl
  have hfSub := DoubleNull.partialV_sub (hUDiff _ hp)
    (S.solutionEps.2.2.2.2.1.differentiableOn (by norm_num) _ hp)
    ((hsolB.2.2.2.2.1.differentiableOn (by norm_num) _ hp).const_mul (1-eps))
  have hfMul := Loc4b.partialV_const_mul hUDiff
    (hsolB.2.2.2.2.1.differentiableOn (by norm_num)) (1-eps) hp
  change partialV D (scalarDifference S.phi S.phiEps eps) p = _ at hfSub
  rw [hfSub,hfMul] at hδf
  rw [hc] at hδf
  have hBg : (1/4:ℝ) ≤ partialV D S.radius p :=
    (by norm_num : (1/4:ℝ) ≤ 1/2).trans (hBk p hp).2.2.2.2.2.2.1
  have hbound := HL eps hε u huA huCurve.2 D D S.OmegaSq S.radius S.phi
    S.OmegaEpsSq S.radiusEps S.phiEps (GtMisc.gt19_solution_two hsolB)
    (GtMisc.gt19_solution_two hsolE)
  rw [hCurve₀,hc₀] at hbound
  have hLog := hbound
    (fun t ht => ⟨hseg t ht,hseg t ht⟩)
    (((hdE.1 _ (hseg u ⟨le_rfl,hpG.2.2.1⟩)).2.mpr rfl).trans
      (((hdB.1 _ (hsub (hseg u ⟨le_rfl,hpG.2.2.1⟩))).2.mpr rfl).symm))
    (fun t ht => by
      obtain ⟨_,_,_,_,hr,hr',_⟩ := hBk (u,t) (hseg t ht)
      rw [abs_of_nonneg hr]
      exact hr'.trans (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hB.trans hBW) (abs_nonneg u)))
    hRd hBg hRvE hPhiB hPhiE
    (hδf.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDW he.1.le) (by positivity)) (by positivity)))
  let g := Model2.renormLapse D S.OmegaSq S.radius
  let ge := Model2.renormLapse D S.OmegaEpsSq S.radiusEps
  have hBg0 : partialV D S.radius p ≠ 0 := ((by norm_num : (0:ℝ)<1/4).trans_le hBg).ne'
  have hEg0 : partialV D S.radiusEps p ≠ 0 := ((by norm_num : (0:ℝ)<1/4).trans_le hRvE).ne'
  have hLogB := o2RiL1_logLapse_differentiable (GtMisc.gt19_solution_two hsolB) hp hBg0
  have hLogE := o2RiL1_logLapse_differentiable (GtMisc.gt19_solution_two hsolE) hp hEg0
  have hEq : EqOn (Model2.renormLapse S.domain S.OmegaSq S.radius) g D := by
    intro t ht
    unfold g Model2.renormLapse
    rw [Model2.partialV_subset hsub hUDiff ht
      (S.solution.2.2.2.1.differentiableOn (by norm_num) _ (hsub ht))]
  have hDiffLog : partialV D (logarithmicGammaDifference g ge eps) p =
      partialV D (fun t => Real.log (ge t)) p -
        (1-eps)^2*partialV D (fun t => Real.log (g t)) p := by
    exact o2J2_logDifference eps (hUDiff _ hp) hLogB hLogE
  change |partialV D (logarithmicGammaDifference _ ge eps) p| ≤ _
  rw [DoubleNull.partialV_congr (show EqOn (logarithmicGammaDifference _ ge eps)
      (logarithmicGammaDifference g ge eps) D from fun t ht => by
        simp only [logarithmicGammaDifference,hEq ht]) hp,hDiffLog]
  have hLoss : 2-alpha-8*theta ≤ 2-q*(q+1)-4*(q+1)*theta := by
    dsimp only [alpha]
    have h := mul_nonneg (sub_nonneg.mpr hq1.le) hTheta.1.le
    nlinarith only [h]
  rw [div_eq_mul_inv] at hLog
  exact hLog.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hX hX1 hLoss)
      (mul_nonneg hC.le he0)) (inv_nonneg.mpr (abs_nonneg _)))

end CriticalCollapse.FrontierRIE
