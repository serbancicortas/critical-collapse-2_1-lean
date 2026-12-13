module

public import CriticalCollapse.Proofs.RiEps.BackgroundIncomingRestriction
public import CriticalCollapse.Proofs.RiEps.EpsilonDifferenceScalar
public import CriticalCollapse.Proofs.RiEps.EpsilonRadiusSecondUOnSource
public import CriticalCollapse.Proofs.RrChainB.DC2Contract

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211 Rrx294

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2): source instantiation of
the incoming scalar difference transport at a fixed source parameter. -/
private theorem secondScalarDifferenceForParameter {n : ℕ} {L eta c : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1)
    (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ))) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ C2 > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ uIn ∈ Ico (-U) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D,
        |partialU D (partialU D (scalarDifference S.phi S.phiEps eps)) p| ≤
          C*eps*theta⁻¹/|p.1|^2*|p.1/p.2|^((1/2:ℝ)+theta) := by
  intro theta
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity), div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  have ht0 := ht.1
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one (by positivity)).2 (by
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hnR]))
  have htInv : 1 ≤ theta⁻¹ := (one_le_inv₀ ht0).2 ht1
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨I,hI,eI,heI,F,hF,TI,hTI,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨J,hJ,TJ,hTJ,UJ,hUJ,eJ,heJ,HJ⟩ := rr63Dc2_sourceContract hn hL heta
  obtain ⟨K,hK,TK,hTK,UK,hUK,eK,heK,HK⟩ := rieDU_epsilonRadiusSecondU_onSource hn hL ht
  have hpar := rr63Dc2I2_backgroundParameter (Λ := L) hn hc
  obtain ⟨US,hUS,S0,hS0,HS⟩ := background_secondU_registered hn hL hpar
  obtain ⟨UT,hUT,T0,hT0,HT⟩ := background_scalar_mixed_registered hn hL hpar
  let N := 1+A+R+B+M+F+J+K+S0+T0
  have hA0 := zero_le_one.trans hA
  have hN : 0 ≤ N := by dsimp [N]; positivity
  obtain ⟨UD,hUD,C,hC,HD⟩ := scalarDifference_secondU_onEpsilonRegion hn hL N hN
  let U := min UA (min UR (min UB (min UM (min I (min UJ (min UK (min US (min UT UD))))))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eR (min eB (min eM (min eI (min eJ (min eK eP)))))
  let C2 := max TI (max TJ TK)
  have he16' : e ≤ 1/16 := (show e ≤ eK by simp only [e,min_le_iff,le_refl,or_true,true_or]).trans heK.2
  have heP' : e ≤ eP := by simp only [e,min_le_iff,le_refl,or_true,true_or]
  refine ⟨C,hC,C2,hTI.trans_le (le_max_left _ _),U,
    lt_min hUA (lt_min hUR (lt_min hUB (lt_min hUM
      (lt_min hI (lt_min hUJ (lt_min hUK (lt_min hUS.1 (lt_min hUT.1 hUD.1)))))))),
    e,⟨lt_min heR (lt_min heB (lt_min heM (lt_min heI (lt_min heJ
      (lt_min heK.1 (by dsimp [eP]; positivity)))))),he16'⟩,?_⟩
  intro uIn hu hsmall eps he S hDB hDE hdB hdE D p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have liftThreshold {Z : ℝ} (hZ : 0 < Z) (h : Z ≤ C2) :
      |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Z) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hUA1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have he16 := (he.2.trans_le ((min_le_left _ _).trans he16')).le
  have he0 : 0 ≤ eps := he.1.le
  have heone : eps ≤ 1 := he16.trans (by norm_num)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hDB,hDE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heP'))
  have hsE := S.solutionEps
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have Ha := HA U e (min_le_left _ _) he16' heP' c hc uIn hu eps he S hDB hDE hdB
  have Hr := HR c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or])) eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or]))
    S hDB hDE hdB hdE
  have Hb := HB c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or])) eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or]))
    S hDB hDE hdB hdE
  have Hm := HM c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or])) eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or]))
    S hDB hDE hdB hdE
  have Hi := HI c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or])) (liftThreshold hTI (le_max_left _ _))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hDB hDE hdB hdE
  have Hj := HJ c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    (liftThreshold hTJ ((le_max_left _ _).trans (le_max_right _ _)))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hDB hDE hdB hdE
  have Hk := HK c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    (liftThreshold hTK ((le_max_right _ _).trans (le_max_right _ _)))
    eps (liftE (by simp only [e,min_le_iff,le_refl,or_true,true_or])) S hDB hDE hdB hdE
  have cut {V : ℝ} (h : U ≤ V) : |uIn| ≤ V := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1,h]
  have Hs := HS uIn hu.2 (cut (by simp only [U,min_le_iff,le_refl,or_true,true_or])) S.OmegaSq S.radius S.phi
    (hDB ▸ S.solution) (hDB ▸ hdB)
  have Ht := HT uIn hu.2 (cut (by simp only [U,min_le_iff,le_refl,or_true,true_or])) S.OmegaSq S.radius S.phi
    (hDB ▸ S.solution) (hDB ▸ hdB)
  rw [← hDB] at Hs Ht
  have Hscale := background_scaledIncomingJets_restrict hsub S.solution.2.1 hsE.2.1
    S.solution.2.2.2.2.1 (1-eps)
  have hScale0 : 0 ≤ 1-eps := sub_nonneg.mpr heone
  have hScale1 : 1-eps ≤ 1 := by linarith only [he.1]
  have hN1 : 1 ≤ N := by dsimp only [N]; linarith only [hA0,hR,hB,hM,hF,hJ,hK,hS0,hT0]
  have hAN : A ≤ N := by dsimp only [N]; linarith only [hR,hB,hM,hF,hJ,hK,hS0,hT0]
  have hRN : R ≤ N := by dsimp only [N]; linarith only [hA0,hB,hM,hF,hJ,hK,hS0,hT0]
  have hBN : B ≤ N := by dsimp only [N]; linarith only [hA0,hR,hM,hF,hJ,hK,hS0,hT0]
  have hMN : M ≤ N := by dsimp only [N]; linarith only [hA0,hR,hB,hF,hJ,hK,hS0,hT0]
  have hFN : F ≤ N := by dsimp only [N]; linarith only [hA0,hR,hB,hM,hJ,hK,hS0,hT0]
  have hJN : J ≤ N := by dsimp only [N]; linarith only [hA0,hR,hB,hM,hF,hK,hS0,hT0]
  have hKN : K ≤ N := by dsimp only [N]; linarith only [hA0,hR,hB,hM,hF,hJ,hS0,hT0]
  have hSN : S0 ≤ N := by dsimp only [N]; linarith only [hA0,hR,hB,hM,hF,hJ,hK,hT0]
  have hTN : T0 ≤ N := by dsimp only [N]; linarith only [hA0,hR,hB,hM,hF,hJ,hK,hS0]
  let a := c^2+theta
  let d := 1+c^2*(c^2+1)/(2*c^2)-c^2*(c^2+1)-4*theta
  have htd : theta ≤ (1-c^2)/20 := ht.2.trans_eq (by rw [hc]; field_simp; ring)
  have hd0 : 0 ≤ d := by
    have hcn : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
    have h : d = (1-c^2)*(3+2*c^2)/2-4*theta := by dsimp [d]; field_simp [hcn]; ring
    rw [h]
    nlinarith only [htd,hc1,mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg c)]
  let ps := fun q => (1-eps)*S.phi q
  let dr := radiusDifference S.radius S.radiusEps
  let dp := scalarDifference S.phi S.phiEps eps
  have hrows (q : ℝ × ℝ) (hq : q ∈ D) :
        let u := |q.1|
        let X := |q.1/q.2|
        let P := X^(c^2)
        1/4 ≤ partialV D S.radiusEps q ∧ 0 ≤ S.radius q ∧ S.radius q ≤ u ∧
        |dr q| ≤ N*eps*(S.radius q)^2*u ∧
        |partialU D dr q| ≤ N*eps*S.radius q*u ∧
        |partialV D dr q| ≤ N*eps*(S.radius q)^2*P*X^theta ∧
        |partialU D (partialU D dr) q| ≤ N*(eps/theta)*u ∧
        |partialU D (partialV D dr) q| ≤ N*(eps/theta)*S.radius q*P*X^theta ∧
        |partialU D S.radiusEps q| ≤ N ∧
        |partialU D (partialU D S.radiusEps) q| ≤ N*u ∧
        |partialU D (partialV D S.radiusEps) q| ≤ N*S.radius q*P ∧
        |partialU D ps q| ≤ N/u ∧
        |partialV D ps q| ≤ N/u*X^(1/2:ℝ) ∧
        |partialU D (partialV D ps) q| ≤ N/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D ps) q| ≤ N/u^2*X^(1/2:ℝ) ∧
        S.radius q*|partialU D (partialU D (partialV D ps)) q| ≤ N/u^2*X^(1/2:ℝ) ∧
        |partialU D dp q| ≤ N*eps ∧
        |partialV D dp q| ≤ N*(eps/theta)*(S.radius q)^2/u*P*X^(1/2:ℝ)*X^theta ∧
        |partialU D (partialV D dp) q| ≤
          N*(eps/theta)*S.radius q/u*P*X^(1/2:ℝ)*X^theta := by
    intro u X P
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hq
    have hqu := hqR.2.1.trans_lt (uEps_neg he.1)
    have hqv := hqR.2.2.2.trans_lt (vCurveEps_neg c L eps q.1 hL hce hqu)
    have hu0 : 0 < u := abs_pos.mpr hqu.ne
    have hv0 : 0 < |q.2| := abs_pos.mpr hqv.ne
    have huLe : u ≤ 1 := by dsimp [u]; rw [abs_of_neg hqu]; linarith only [hqR.1,hu1]
    have hx0 : 0 < X := by dsimp [X]; rw [abs_div]; positivity
    have hpowEq : X^a = P*X^theta := Real.rpow_add hx0 _ _
    have hhalf : |q.1*q.2|^(-1/2:ℝ) = X^(1/2:ℝ)/u := by
      have huWeight : u^(-1/2:ℝ) = u^(1/2:ℝ)*u⁻¹ := by
        rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]
        congr 1 <;> ring
      rw [abs_mul,Real.mul_rpow hu0.le hv0.le]
      change u^(-1/2:ℝ)*|q.2|^(-1/2:ℝ) = _
      rw [huWeight,show (-1/2:ℝ) = -(1/2:ℝ) by ring,Real.rpow_neg hv0.le]
      dsimp only [X]
      rw [abs_div,Real.div_rpow hu0.le hv0.le]
      simp only [div_eq_mul_inv]
      ring
    have hZ : u^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta) =
        P*X^(1/2:ℝ)*X^theta/u := by
      have htarget : P*X^(1/2:ℝ)*X^theta/u = X^a*(X^(1/2:ℝ)/u) := by rw [hpowEq]; ring
      rw [htarget,← hhalf]
      dsimp [X,a]
      rw [show c^2-1/2+theta = c^2+theta+(-1/2:ℝ) by ring,
        show -c^2-1/2-theta = -(c^2+theta)+(-1/2:ℝ) by ring,
        Real.rpow_add hu0,Real.rpow_add hv0,abs_div,abs_mul,Real.mul_rpow hu0.le hv0.le,
        Real.div_rpow hu0.le hv0.le,Real.rpow_neg hv0.le,div_eq_mul_inv]
      ring
    obtain ⟨hU,hV,_,_,hr0,hrU,_,_,_,_,_,_,_⟩ := Ha q hq
    obtain ⟨_,_,hRV,hRU,_,_,_,hRUV,_,_,_⟩ := Hm q hq
    obtain ⟨_,_,hDRV,hDRU,hDR⟩ := Hr q hq
    obtain ⟨_,hDU,_,hDRUV,_,_,_,_⟩ := Hb q hq
    obtain ⟨_,_,hDV,_,hDUV⟩ := Hi q hq
    have hDRUU := (Hj q hq).2.2.2.2.2
    have hRUU := Hk q hq
    have hHsp := Hs q (hsub hq)
    have hHtp := Ht q (hsub hq)
    have hU' : |partialU D ps q| ≤ A/u := by
      have hscale := background_scaledIncomingJets_restrict (Subset.rfl : D ⊆ D) hs.2.1 hs.2.1
        hs.2.2.2.2.1 (1-eps)
      rw [hscale.1 hq,abs_mul,abs_of_nonneg hScale0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hScale1).trans hU
    have hV' : |partialV D ps q| ≤ A/u*X^(1/2:ℝ) := by
      have hscale := background_scaledIncomingJets_restrict (Subset.rfl : D ⊆ D) hs.2.1 hs.2.1
        hs.2.2.2.2.1 (1-eps)
      rw [hscale.2.1 hq,abs_mul,abs_of_nonneg hScale0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hScale1).trans (hV.trans_eq (by rw [hhalf]; ring))
    have hUV' : |partialU D (partialV D ps) q| ≤ T0/u^2*X^(1/2:ℝ) := by
      rw [Hscale.2.2.1 hq,abs_mul,abs_of_nonneg hScale0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hScale1).trans hHtp
    have hUU' : |partialU D (partialU D ps) q| ≤ S0/u^2*X^(1/2:ℝ) := by
      rw [Hscale.2.2.2.1 hq,abs_mul,abs_of_nonneg hScale0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hScale1).trans hHsp.1
    have hUUV' : S.radius q*|partialU D (partialU D (partialV D ps)) q| ≤ S0/u^2*X^(1/2:ℝ) := by
      rw [Hscale.2.2.2.2 hq,abs_mul,abs_of_nonneg hScale0]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hScale1) hr0).trans hHsp.2
    refine ⟨hRV.1,hr0,hrU,hDR.trans (by gcongr),hDRU.trans (by gcongr),?_,?_,?_,?_,
      hRUU.trans (by gcongr),hRUV.trans (by gcongr),hU'.trans (by gcongr),hV'.trans (by gcongr),
      hUV'.trans (by gcongr),hUU'.trans (by gcongr),hUUV'.trans (by gcongr),?_,?_,?_⟩
    · change |partialV D dr q| ≤ R*eps*(S.radius q)^2*X^a at hDRV
      rw [hpowEq] at hDRV
      exact hDRV.trans ((by gcongr : R*eps*(S.radius q)^2*(P*X^theta) ≤ N*eps*(S.radius q)^2*(P*X^theta)).trans_eq (by ring))
    · exact hDRUU.trans ((by gcongr : J*eps*theta⁻¹*u ≤ N*eps*theta⁻¹*u).trans_eq (by rw [div_eq_mul_inv]; ring))
    · change |partialU D (partialV D dr) q| ≤ B*eps*theta⁻¹*S.radius q*X^a at hDRUV
      rw [hpowEq] at hDRUV
      exact hDRUV.trans ((by gcongr : B*eps*theta⁻¹*S.radius q*(P*X^theta) ≤ N*eps*theta⁻¹*S.radius q*(P*X^theta)).trans_eq (by rw [div_eq_mul_inv]; ring))
    · rw [abs_of_nonpos (by linarith only [hRU.1] : partialU D S.radiusEps q ≤ 0)]
      exact hRU.2.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hN1)
    · exact hDU.trans ((mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hu0.le huLe hd0)).trans (by gcongr))
    · change |partialV D dp q| ≤ F*eps*theta⁻¹*(S.radius q)^2*
          (u^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)) at hDV
      rw [hZ] at hDV
      exact hDV.trans ((by gcongr : F*eps*theta⁻¹*(S.radius q)^2*(P*X^(1/2:ℝ)*X^theta/u) ≤
        N*eps*theta⁻¹*(S.radius q)^2*(P*X^(1/2:ℝ)*X^theta/u)).trans_eq (by rw [div_eq_mul_inv]; ring))
    · change |partialU D (partialV D dp) q| ≤ F*eps*theta⁻¹*S.radius q*
          (u^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)) at hDUV
      rw [hZ] at hDUV
      exact hDUV.trans ((by gcongr : F*eps*theta⁻¹*S.radius q*(P*X^(1/2:ℝ)*X^theta/u) ≤
        N*eps*theta⁻¹*S.radius q*(P*X^(1/2:ℝ)*X^theta/u)).trans_eq (by rw [div_eq_mul_inv]; ring))
  have hpE : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have heQ : D = regionIEps uIn (uEps eps) c L eps := hDE
  rw [heQ] at hrows ⊢
  exact HD c hc uIn (liftU (by simp only [U,min_le_iff,le_refl,or_true,true_or]))
    eps (liftE he16') S.OmegaSq S.radius S.phi S.OmegaEpsSq S.radiusEps S.phiEps
    (heQ ▸ hs) (hDE ▸ hsE) (hDE ▸ hdE) theta ht0 ht1 hrows p hpE

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2): D-uu on the prescribed
developments, at a common cutoff and constant for both signs of c. -/
theorem rieDU_secondScalar_onSource {n : ℕ} {L eta : ℝ}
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
      ∀ p ∈ D,
        |partialU D (partialU D (scalarDifference S.phi S.phiEps eps)) p| ≤
          C*eps*theta⁻¹/|p.1|^2*|p.1/p.2|^((1/2:ℝ)+theta) := by
  intro theta
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  let c0 := Real.sqrt x
  have hc0 : c0^2 = x := Real.sq_sqrt hx
  obtain ⟨P,hP,TP,hTP,UP,hUP,eP,heP,HP⟩ :=
    secondScalarDifferenceForParameter hn hL heta hc0
  obtain ⟨M,hM,TM,hTM,UM,hUM,eM,heM,HM⟩ :=
    secondScalarDifferenceForParameter hn hL heta
      (show (-c0)^2 = x by rw [neg_sq,hc0])
  let C := max P M
  let T := max TP TM
  let U := min UP UM
  let e := min eP eM
  refine ⟨C,hP.trans_le (le_max_left _ _),T,hTP.trans_le (le_max_left _ _),
    U,lt_min hUP hUM,e,⟨lt_min heP.1 heM.1,(min_le_left _ _).trans heP.2⟩,?_⟩
  intro c hc uIn hu hs eps he S hDB hDE hdB hdE D p hp
  have hsplit : c = c0 ∨ c = -c0 := by
    have hprod : (c-c0)*(c+c0) = 0 := by nlinarith only [show c^2 = x from hc,hc0]
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have liftT {Z : ℝ} (hz : 0 < Z) (h : Z ≤ T) :
      |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Z) :=
    hs.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have ht : 0 < theta := div_pos heta.1 (by positivity)
  have he0 : 0 ≤ eps := he.1.le
  have hfactor : 0 ≤ eps*theta⁻¹/|p.1|^2*|p.1/p.2|^((1/2:ℝ)+theta) := by positivity
  have grow {Z : ℝ} (h : Z ≤ C) :
      Z*eps*theta⁻¹/|p.1|^2*|p.1/p.2|^((1/2:ℝ)+theta) ≤
      C*eps*theta⁻¹/|p.1|^2*|p.1/p.2|^((1/2:ℝ)+theta) := by
    convert mul_le_mul_of_nonneg_right h hfactor using 1 <;> ring
  rcases hsplit with rfl | rfl
  · exact (HP uIn (liftU (min_le_left _ _)) (liftT hTP (le_max_left _ _))
      eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE p hp).trans (grow (le_max_left _ _))
  · exact (HM uIn (liftU (min_le_right _ _)) (liftT hTM (le_max_right _ _))
      eps (liftE (min_le_right _ _)) S hDB hDE hdB hdE p hp).trans (grow (le_max_right _ _))

end CriticalCollapse.RiEps
