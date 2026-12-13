module

public import CriticalCollapse.Proofs.RrChainB.E2SourceRadiusQuotient
public import CriticalCollapse.Proofs.RrChainB.E2ScalarWeights
public import CriticalCollapse.Proofs.RrChainB.GammaSecondClosure
public import CriticalCollapse.Proofs.Prio7.SourceSecondScalar

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

/-- Linearity gives the two outgoing epsilon scalar jets as the scaled
background jets plus the corresponding difference jets. -/
private theorem outgoingScalarDifferenceJets {D : Set (ℝ × ℝ)} {phi phiE : ℝ × ℝ → ℝ}
    {eps : ℝ} (hD : UniqueDiffOn ℝ D)
    (hphi : ContDiffOn ℝ 2 phi D) (hphiE : ContDiffOn ℝ 2 phiE D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D phiE p = (1-eps)*partialV D phi p+
      partialV D (scalarDifference phi phiE eps) p ∧
    partialV D (partialV D phiE) p = (1-eps)*partialV D (partialV D phi) p+
      partialV D (partialV D (scalarDifference phi phiE eps)) p := by
  have h1 : EqOn (partialV D (scalarDifference phi phiE eps))
      (fun q => partialV D phiE q-(1-eps)*partialV D phi q) D := by
    intro q hq
    have hf := hphi.differentiableOn (by norm_num) q hq
    have hfe := hphiE.differentiableOn (by norm_num) q hq
    unfold scalarDifference
    rw [partialV_sub (hD q hq) hfe (hf.const_mul _),GT03.partialV_const_mul _ (hD q hq) hf]
  constructor
  · rw [h1 hp]; ring
  · have dphi := differentiableWithinAt_partialV hphi hD hp
    have dphiE := differentiableWithinAt_partialV hphiE hD hp
    rw [partialV_congr h1 hp,partialV_sub (hD _ hp) dphiE (dphi.const_mul _),
      GT03.partialV_const_mul _ (hD _ hp) dphi]
    ring

/-- RR-63-DC2-E2 §4.4: assemble the five differentiated log terms
and transfer the two background and relative log jets to gamma. The
I2 absorption requirement is met inside the common cone cutoff. -/
theorem rr63Dc2E2_sourceContract {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q/partialV D S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      ∀ p ∈ D,
        |partialV D (partialV D (fun q => ge q-g q)) p| ≤
          C*eps*theta⁻¹^3/|p.2|^2*|p.1/p.2|^(c^2+4*theta) := by
  intro theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  have ht0 := ht.1
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one hden).2 (by linarith only [hnR]))
  have hInv := (one_le_inv₀ ht0).mpr ht1
  obtain ⟨K,hK,UK,hUK,eK,heK,HK⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨G,hG,UG,hUG,_,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨D2,hD2,T2,hT2,U2,hU2,e2,he2,H2⟩ := Prio7.rr63Dc2_sourceSecondScalar hn hL heta
  obtain ⟨UI,hUI,eI,heI,I,hI,TI,hTI,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rr63Dc2E2_sourceRadiusQuotient hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_actualSmallWeight hn hL
  obtain ⟨T,hT,HT⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨eP,heP,heP16,HP⟩ := RrChainA.rrP_regionWidths hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hx : x = 1-1/(2*(n:ℝ)) := by dsimp [x]; field_simp
  have hx1 : x < 1 := by rw [hx]; linarith only [show 0 < 1/(2*(n:ℝ)) by positivity]
  have hpow : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by
      dsimp [x]
      exact add_pos_of_nonneg_of_pos
        (div_nonneg (by linarith only [hnR]) (by positivity)) (by norm_num))]
  let Q0 := max T2 TI
  have hQ0 : 0 < Q0 := hT2.trans_le (le_max_left _ _)
  obtain ⟨Us,hUs,Hs⟩ := LocRi191.improveA3_small_rpow Q0 _ hQ0.le hpow
  let U := min UK (min UB (min UA (min UG (min U2 (min UI (min UR Us))))))
  let eP4 := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eK (min eB (min e2 (min eI (min eR (min eP eP4)))))
  let F := A+D2+I+R
  let Cphi := F*(1+theta⁻¹*T+2*W)
  let L1 := 4*F^2+(9*F^2+8*F^2*W+16*F^3*W)
  let Clog := (3+8*W)*(6+Cphi+16*Cphi*W)^3
  let Cxi := K+2*G
  have hA0 := zero_le_one.trans hA
  have hG0 := zero_le_one.trans hG
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hphiF : F ≤ Cphi := by
    dsimp [Cphi]
    nlinarith only [mul_nonneg hF (show 0 ≤ theta⁻¹*T+2*W by positivity)]
  obtain ⟨C,hC,HC⟩ := rr63Dc2E2_uniformGammaClosure G L1 Cxi B Clog (Cxi*(1+4*Real.log 2)) hG0
  refine ⟨C,hC,U,lt_min hUK (lt_min hUB (lt_min hUA (lt_min hUG
    (lt_min hU2 (lt_min hUI (lt_min hUR hUs)))))),
    e,lt_min heK (lt_min heB (lt_min he2 (lt_min heI (lt_min heR
      (lt_min heP (by dsimp [eP4]; positivity)))))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D g ge p hp
  have hhU : U ≤ UK ∧ U ≤ UB ∧ U ≤ UA ∧ U ≤ UG ∧ U ≤ U2 ∧ U ≤ UI ∧ U ≤ UR ∧ U ≤ Us := by
    simp [U,min_le_iff]
  obtain ⟨hUK',hUB',hUA',hUG',hU2',hUI',hUR',hUs'⟩ := hhU
  have hhE : e ≤ eK ∧ e ≤ eB ∧ e ≤ e2 ∧ e ≤ eI ∧ e ≤ eR ∧ e ≤ eP ∧ e ≤ eP4 := by
    simp [e,min_le_iff]
  obtain ⟨heK',heB',he2',heI',heR',heP',heP4'⟩ := hhE
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he0 := he.1
  have he16' := heP'.trans heP16
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hei : eps ∈ Icc (0:ℝ) 1 := ⟨he0.le,he1⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hU1 := hUA'.trans hUA1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Q0) := by
    have H := Hs |uIn| ⟨abs_nonneg _,huAbs.trans hUs'⟩
    rw [hc]
    apply (le_div_iff₀ (show 0 < 2*Q0 by positivity)).2
    nlinarith only [H]
  have reduceT {Z : ℝ} (hz : 0 < Z) (h : Z ≤ Q0) : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*Z) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he0.le he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he0 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heP4'))
  have hsE := S.solutionEps
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hBg := HA U e hUA' he16' heP4' c hc uIn hu eps he S hdomB hdomE hdB
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have ⟨hpU,hpV,_,_,hpone,_,_,hlogX⟩ :=
    HP c eps uIn hc he0 (he.2.le.trans ((min_le_left _ _).trans heP')) hu1 p hpR
  let V := |p.2|
  let X := |p.1/p.2|
  let h := X^(-1/2:ℝ)
  let Q := X^theta
  let j := theta⁻¹
  let s := X^(c^2)
  let u := |p.1|
  have hV0 : 0 < V := abs_pos.mpr hpV.ne
  have hX1 : 1 ≤ X := by
    dsimp [X]
    rw [abs_div,le_div_iff₀ hV0,one_mul,abs_of_neg hpU]
    dsimp only [V]
    rw [abs_of_neg hpV]
    exact neg_le_neg hpR.2.2.1
  have hX0 := zero_lt_one.trans_le hX1
  have hXu : X*V = u := by dsimp only [X,V,u]; rw [abs_div,div_mul_cancel₀ _ hV0.ne']
  have huX : u = V*X := by rw [mul_comm,hXu]
  have hh0 : 0 ≤ h := Real.rpow_nonneg hX0.le _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
  have hh2 : X*h^2 = 1 := by
    dsimp [h]
    rw [← Real.rpow_two,← Real.rpow_mul hX0.le,show (-1/2:ℝ)*2 = -1 by norm_num,
      Real.rpow_neg_one,mul_inv_cancel₀ hX0.ne']
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hX1 ht0.le
  have hs0 : 0 ≤ s := Real.rpow_nonneg hX0.le _
  obtain ⟨_,hφv,hφvv,_,hr,hrU,_,_,_,_,_,hRvV,_⟩ := hBg p hp
  have hW0 := HW c eps uIn hc he0 he16 hu1 p hpR u (abs_nonneg _) le_rfl
  have huw : u^2*s ≤ W := hW0.trans (mul_le_of_le_one_right hW.le (Real.rpow_le_one
    (abs_nonneg uIn) (huAbs.trans hU1) (by simpa only [hc] using hpow.le)))
  have hru := (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hrU (abs_nonneg _)).trans_eq
    (by ring)) hs0).trans huw
  have hr2 : (S.radius p)^2*s ≤ W := (by gcongr : (S.radius p)^2*s ≤ u^2*s).trans huw
  have htheta : theta ≤ (1-c^2)/20 := ht.2.trans_eq (by rw [hc]; field_simp; ring)
  have hshift : c^2+theta ≤ 1 := by linarith only [htheta,hc1]
  have hshiftPow : 0 ≤ 2-(c^2+theta)*(c^2+theta+1) := by
    have H := mul_nonneg (sub_nonneg.mpr hshift) (show 0 ≤ c^2+theta+2 by positivity)
    nlinarith only [H]
  have hT0 := HT c eps uIn (c^2+theta) hc (le_add_of_nonneg_right ht0.le) hshift he0 he16 hu1
    p hpR (S.radius p) hr hrU
  have hr2Q : (S.radius p)^2*s*Q ≤ T := by
    rw [mul_assoc,← Real.rpow_add hX0]
    exact hT0.trans (mul_le_of_le_one_right hT.le (Real.rpow_le_one (abs_nonneg _)
      (huAbs.trans hU1) hshiftPow))
  have hAF : A ≤ F := by dsimp [F]; linarith only [hD2,hI,hR]
  have hIF : I ≤ F := by dsimp [F]; linarith only [hA0,hD2,hR]
  have hDF : D2 ≤ F := by dsimp [F]; linarith only [hA0,hI,hR]
  have hRF : R ≤ F := by dsimp [F]; linarith only [hA0,hI,hD2]
  have hid (a : ℝ) : |p.1|^a*|p.2|^(-a-1) = V⁻¹*X^a :=
    (Prio7.rr63Dc2_similarityWeightIdentities (s := a) hpU.ne hpV.ne).2.2.2
  have hφv' : |partialV D S.phi p| ≤ F/V*h := by
    have H := (Prio7.rr63Dc2_similarityWeightIdentities (s := c^2) hpU.ne hpV.ne).1
    rw [H] at hφv
    exact hφv.trans (by
      change A*(V⁻¹*h) ≤ _
      calc _ ≤ F*(V⁻¹*h) := by gcongr
           _ = _ := by ring)
  have hφvv' : |partialV D (partialV D S.phi) p| ≤ F*(V⁻¹^2*h+S.radius p/V*s) := by
    have H : |partialV D (partialV D S.phi) p| ≤ A*
        (|p.1|^(-1/2:ℝ)*|p.2|^(-3/2:ℝ)+S.radius p*(|p.1|^(c^2)*|p.2|^(-c^2-1))) :=
      hφvv.trans_eq (by ring)
    rw [(Prio7.rr63Dc2_similarityWeightIdentities (s := c^2) hpU.ne hpV.ne).2.1,
      hid (c^2)] at H
    exact H.trans (by
      calc _ ≤ F*(V⁻¹^2*h+S.radius p*(V⁻¹*s)) := by gcongr
           _ = _ := by ring)
  let f := scalarDifference S.phi S.phiEps eps
  have hI0 := (HI c hc uIn (liftU hUI') (reduceT hTI (le_max_right _ _)) eps (liftE heI')
    S hdomB hdomE hdB hdE p hp).2.2.1
  have hAV0 := H2 c hc uIn (liftU hU2') (reduceT hT2 (le_max_left _ _)) eps (liftE he2')
    S hdomB hdomE hdB hdE p hp
  have hA1 : |partialV D f p| ≤ F*eps*j*(S.radius p)^2/V*s*h*Q := by
    change |partialV D f p| ≤ I*eps*j*(S.radius p)^2*
      (|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) at hI0
    have hex : -c^2-1/2-theta = -(c^2-1/2+theta)-1 := by ring
    rw [hex,hid (c^2-1/2+theta),Real.rpow_add hX0,Real.rpow_sub hX0] at hI0
    have hInvH : (X^(1/2:ℝ))⁻¹ = h := by
      dsimp only [h]
      rw [show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg hX0.le]
    rw [div_eq_mul_inv,hInvH] at hI0
    exact hI0.trans (by calc _ ≤ F*eps*j*(S.radius p)^2*(V⁻¹*(s*h*Q)) := by gcongr
                            _ = _ := by ring)
  have hA2 : |partialV D (partialV D f) p| ≤ F*eps*j^2*S.radius p/V*s*Q := by
    have HA : |partialV D (partialV D f) p| ≤ D2*eps*j^2*S.radius p*
        (|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta)) := hAV0.trans_eq (by ring)
    rw [show -c^2-1-theta = -(c^2+theta)-1 by ring,hid (c^2+theta),Real.rpow_add hX0] at HA
    exact HA.trans (by calc _ ≤ F*eps*j^2*S.radius p*(V⁻¹*(s*Q)) := by gcongr
                             _ = _ := by ring)
  have hhV : ∀ q ∈ D, 0 < partialV D S.radius q := fun q hq =>
    (by norm_num : (0:ℝ) < 1/2).trans_le (hBg q hq).2.2.2.2.2.2.1
  have hhVE : ∀ q ∈ D, 0 < partialV D S.radiusEps q :=
    rrF1D_epsilonOutgoing hL.le hce (uEps_neg he0) S hdomE rfl hdE
  have hrv : (1/4:ℝ) ≤ partialV D S.radius p :=
    (by norm_num : (1/4:ℝ) ≤ 1/2).trans (hBg p hp).2.2.2.2.2.2.1
  have hR2 : |partialV D (partialV D S.radius) p| ≤ F*S.radius p*X*s := by
    apply hRvV.trans
    change A*S.radius p*X^(c^2+1) ≤ _
    rw [Real.rpow_add hX0,Real.rpow_one]
    calc _ ≤ F*S.radius p*(s*X) := by gcongr
         _ = _ := by ring
  have jets := outgoingScalarDifferenceJets (eps := eps) hsE.2.1 (hsB.2.2.2.2.1.of_le (by norm_num))
    (hsE.2.2.2.2.1.of_le (by norm_num)) hp
  have hscalar := rr63Dc2E2_scalarWeights hV0 hr hs0 ⟨hh0,hh1⟩ hQ1 hInv hei hF hW.le hT.le
    hXu hh2 hru hr2Q hφv' hφvv' hA1 hA2 rfl rfl jets.1 jets.2
  obtain ⟨hqr,hqrv⟩ := HR c hc uIn (liftU hUR') eps (liftE heR') S hdomB hdomE hdB hdE p hp
  have hQR : _ := hqr.trans (by
    change R*eps*((S.radius p)^2*u+(S.radius p)^3*X^(c^2+theta)) ≤
      Cphi*eps*((S.radius p)^2*u+(S.radius p)^3*s*Q)
    rw [Real.rpow_add hX0]
    calc _ ≤ Cphi*eps*((S.radius p)^2*u+(S.radius p)^3*(s*Q)) := by gcongr; exact hRF.trans hphiF
         _ = _ := by ring)
  have hQrv : _ := hqrv.trans (by
    change R*eps*j*S.radius p/V*Q ≤ Cphi*eps*j*S.radius p/V*Q
    gcongr
    exact hRF.trans hphiF)
  let fs := fun q => (1-eps)*S.phi q
  have hφreg : ContDiffOn ℝ 2 S.phi D := hsB.2.2.2.2.1.of_le (by norm_num)
  have hScale1 : EqOn (partialV D fs) (fun q => (1-eps)*partialV D S.phi q) D := by
    intro q hq
    exact GT03.partialV_const_mul _ (hsE.2.1 q hq)
      (hφreg.differentiableOn (by norm_num) q hq)
  have hScale2 : partialV D (partialV D fs) p = (1-eps)*partialV D (partialV D S.phi) p := by
    rw [partialV_congr hScale1 hp, GT03.partialV_const_mul _ (hsE.2.1 p hp)
      (differentiableWithinAt_partialV hφreg hsE.2.1 hp)]
  have hPs1 : |partialV D fs p| ≤ Cphi/V*h := by
    rw [hScale1 hp]
    exact hscalar.2.1
  have hPs2 : |partialV D (partialV D fs) p| ≤ Cphi*j^2/V^2*h*Q := by
    rw [hScale2]
    exact hscalar.2.2.2
  have hell2 := rr63Dc2E2_sourceLogSecond hsB hsE hhV hhVE hp hr hrU (hrU.trans hpone)
    hV0 hX1 huX hh0 hh1 hh2 hs0 hQ1 hInv
    (show 0 ≤ Cphi by dsimp [Cphi]; positivity) hW.le he0.le hr2 hrv
    (hR2.trans (by gcongr)) hQR hQrv
    (hA1.trans (by gcongr)) (hA2.trans (by gcongr))
    hscalar.1 hPs1 hscalar.2.2.1 hPs2
  obtain ⟨hbg1,hbg2⟩ := rr63Dc2E2_backgroundLogOnDomain hsB hhV hp hr hrU hV0 hX0 huX
    hh0 hh1 hh2 hs0 hF hW.le hr2 hrv hφv' hφvv' hR2
  obtain ⟨_,hgPos,hgBound⟩ := HG c uIn hc hu.2 (huAbs.trans hUG') S.OmegaSq S.radius S.phi
    (hdomB ▸ S.solution) (hdomB ▸ hdB)
  rw [← hdomB] at hgPos hgBound
  let gB := fun q => S.OmegaSq q/partialV S.domain S.radius q
  have hgEq : EqOn g gB D := by
    intro q hq
    dsimp [g,gB]
    rw [Model2.partialV_subset hsub hsE.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hsub hq))]
  have hGpos : ∀ q ∈ D, 0 < g q := fun q hq =>
    div_pos (hsB.2.2.2.2.2.1 q hq) (hhV q hq)
  have hGEpos : ∀ q ∈ D, 0 < ge q := fun q hq =>
    div_pos (hsE.2.2.2.2.2.1 q hq) (hhVE q hq)
  have hG2 : ContDiffOn ℝ 2 g D := (hsB.2.2.1.of_le (by norm_num)).div
    (contDiffOn_partialV (n := 2) (hsB.2.2.2.1.of_le (by norm_num)) hsB.2.1)
    (fun q hq => (hhV q hq).ne')
  have hGE2 : ContDiffOn ℝ 2 ge D := (hsE.2.2.1.of_le (by norm_num)).div
    (contDiffOn_partialV (n := 2) (hsE.2.2.2.1.of_le (by norm_num)) hsE.2.1)
    (fun q hq => (hhVE q hq).ne')
  have hGamma := hgBound p (hsub hp)
  have hlg := (HK c hc uIn (liftU hUK') eps (liftE heK') S hdomB hdomE hdB hdE p hp).2.1
  have hpow' : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
    nlinarith only [htheta,hc1,sq_nonneg (1-c^2)]
  have hell0 : |logarithmicGammaDifference g ge eps p| ≤ K*eps := by
    have H := hlg.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one (abs_nonneg _) hpone hpow'))
    simpa only [logarithmicGammaDifference,hgEq hp] using H
  have hell1 := (HB c hc uIn (liftU hUB') eps (liftE heB') S hdomB hdomE hdB hdE p hp).2.2.2.2.2.1
  have hXcap : eps*Real.log X ≤ 4*Real.log 2 := by simpa only [X,abs_div] using hlogX
  have hXi : |Real.log (ge p)-Real.log (g p)| ≤ Cxi*eps*(1+Real.log X) := by
    have hlogX0 := Real.log_nonneg hX1
    have hfac : |eps*(2-eps)| ≤ 2*eps := by
      rw [abs_of_nonneg (mul_nonneg he0.le (by linarith only [he1]))]
      nlinarith only [sq_nonneg eps]
    rw [(gamma_log_conversion (eps := eps) (hGpos p hp) (hGEpos p hp)).1]
    calc
      _ ≤ |logarithmicGammaDifference g ge eps p|+|eps*(2-eps)*Real.log (g p/2)| :=
        abs_sub _ _
      _ ≤ K*eps+(2*eps)*(G*(1+Real.log X)) := by
        rw [abs_mul,hgEq hp]
        exact add_le_add hell0 (mul_le_mul hfac hGamma.2.1 (abs_nonneg _) (by positivity))
      _ ≤ _ := by dsimp only [Cxi]; nlinarith only [mul_nonneg (mul_nonneg hK.le he0.le) hlogX0]
  have hXiM : |Real.log (ge p)-Real.log (g p)| ≤ Cxi*(1+4*Real.log 2) :=
    hXi.trans (by
      have H : eps*(1+Real.log X) ≤ 1+4*Real.log 2 := by nlinarith only [hXcap,he1]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H (show 0 ≤ Cxi by dsimp [Cxi]; positivity))
  have hgB : |g p| ≤ G*X^(c^2) := (hgEq hp).symm ▸ hGamma.1
  have hpowQ : X^(2*theta) = Q^2 := by
    dsimp only [Q]
    rw [show 2*theta = theta*2 by ring,Real.rpow_mul hX0.le,Real.rpow_two]
  have hL1a : 4*F^2 ≤ L1 := le_add_of_nonneg_right (by positivity)
  have hL1b : 9*F^2+8*F^2*W+16*F^3*W ≤ L1 := le_add_of_nonneg_left (by positivity)
  exact HC theta eps X V (c^2) ht0 ht1 hei hX1 hV0 D g ge hsE.2.1 hG2 hGE2 hGpos hGEpos p hp
    hgB (hbg1.trans (div_le_div_of_nonneg_right hL1a hV0.le))
    (hbg2.trans (div_le_div_of_nonneg_right hL1b (sq_nonneg V)))
    hXi hXiM hell1 (by rw [hpowQ]; exact hell2)

end CriticalCollapse.RrChainB
