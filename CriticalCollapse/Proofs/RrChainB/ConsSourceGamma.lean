module

public import CriticalCollapse.Proofs.RrChainB.E2SourceGamma
public import CriticalCollapse.Proofs.RrChainB.ConsGammaMajorants
public import CriticalCollapse.Proofs.RrChainB.ConsBondiPullback
public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric
public import CriticalCollapse.Proofs.Prio7.SourceOutgoingGammaBounds

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

private theorem gammaWeightFactors (C eps j s q V : ℝ) :
    C*(eps*j^3*s/V^2*q) = C*eps*j^3/V^2*(s*q) := by ring

/-- RR-63-DC2-CONS, review C-1: I-g at order two on the full
background and epsilon Bondi images. -/
theorem rr63Dc2Cons_sourceGammaSecond {n : ℕ} {L eta : ℝ}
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
      let chart := Gt36.bondiMap S.radius
      let chartE := Gt36.bondiMap S.radiusEps
      let B := chart '' S.domain
      let BE := chartE '' D
      let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let G := fun q => g (Function.invFunOn chart S.domain q)
      let GE := fun q => ge (Function.invFunOn chartE D q)
      ∀ p ∈ D,
        |partialV BE (partialV BE GE) (chartE p)-partialV B (partialV B G) (chart p)| ≤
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
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,HJ⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨A,hA,UA,hUA,hUA1,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨G0,hG0,UG,hUG,_,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨E1,hE1,U1,hU1,e1,he1,H1⟩ := Prio7.rr63Db_sourceGammaSharp hn hL ht
  obtain ⟨E2,hE2,U2,hU2,e2,he2,H2⟩ := rr63Dc2E2_sourceContract hn hL heta
  obtain ⟨M,hM,UM,hUM,_,eM,heM,heM16,heMP,HM⟩ := Prio7.rr63Dc2_sourceOutgoingGammaBounds hn hL ht
  obtain ⟨_,_,UR,hUR,eR,heR,HR⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_actualSmallWeight hn hL
  obtain ⟨eP,heP,heP16,HP⟩ := RrChainA.rrP_regionWidths hn hL
  let U := min UK (min UJ (min UA (min UG (min U1 (min U2 (min UM UR))))))
  let e := min eK (min eJ (min e1 (min e2 (min eM (min eR eP)))))
  let BL := 4*A^2+(9*A^2+8*A^2*W+16*A^3*W)
  let F := A+K+J+E1+E2+M+G0*(BL+BL^2)+G0*BL
  let C := 16*F+256*F^2*W+768*F^3*W^2
  have hA0 := zero_le_one.trans hA
  have hG00 := zero_le_one.trans hG0
  have hBL : 0 ≤ BL := by dsimp [BL]; positivity
  have hG1 : 0 ≤ G0*BL := by positivity
  have hG2 : 0 ≤ G0*(BL+BL^2) := by positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hF0 : 0 ≤ F := hF.le
  have hAF : A ≤ F := by dsimp only [F]; linarith only [hK,hJ,hE1,hE2,hM,
    hG2,hG1]
  have hKF : K ≤ F := by dsimp only [F]; linarith only [hA0,hJ,hE1,hE2,hM,
    hG2,hG1]
  have hJF : J ≤ F := by dsimp only [F]; linarith only [hA0,hK,hE1,hE2,hM,
    hG2,hG1]
  have hE1F : E1 ≤ F := by dsimp only [F]; linarith only [hA0,hK,hJ,hE2,hM,
    hG2,hG1]
  have hE2F : E2 ≤ F := by dsimp only [F]; linarith only [hA0,hK,hJ,hE1,hM,
    hG2,hG1]
  have hMF : M ≤ F := by dsimp only [F]; linarith only [hA0,hK,hJ,hE1,hE2,
    hG2,hG1]
  have hGB1 : G0*BL ≤ F := by dsimp only [F]; linarith only [hA0,hK,hJ,hE1,hE2,hM,
    hG2]
  have hGB2 : G0*(BL+BL^2) ≤ F := by dsimp only [F]; linarith only [hA0,hK,hJ,hE1,hE2,hM,
    hG1]
  refine ⟨C,by dsimp [C]; positivity,U,
    lt_min hUK (lt_min hUJ (lt_min hUA (lt_min hUG (lt_min hU1 (lt_min hU2 (lt_min hUM hUR)))))),
    e,lt_min heK (lt_min heJ (lt_min he1 (lt_min he2 (lt_min heM (lt_min heR heP))))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D chart chartE B BE g ge GB GE p hp
  obtain ⟨hUK',hUJ',hUA',hUG',hU1',hU2',hUM',hUR'⟩ :
      U ≤ UK ∧ U ≤ UJ ∧ U ≤ UA ∧ U ≤ UG ∧ U ≤ U1 ∧ U ≤ U2 ∧ U ≤ UM ∧ U ≤ UR := by simp [U,min_le_iff]
  obtain ⟨heK',heJ',he1',he2',heM',heR',heP'⟩ :
      e ≤ eK ∧ e ≤ eJ ∧ e ≤ e1 ∧ e ≤ e2 ∧ e ≤ eM ∧ e ≤ eR ∧ e ≤ eP := by simp [e,min_le_iff]
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he0 := he.1
  have he16' := heM'.trans heM16
  have heP4' := heM'.trans heMP
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hei : eps ∈ Icc (0:ℝ) 1 := ⟨he0.le,he1⟩
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hU1 := hUA'.trans hUA1
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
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
  let Q₄ := X^(4*theta)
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
  have hpow : 0 ≤ 2-c^2*(c^2+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
  have hW0 := HW c eps uIn hc he0 he16 hu1 p hpR u (abs_nonneg _) le_rfl
  have huw : u^2*s ≤ W := hW0.trans (mul_le_of_le_one_right hW.le (Real.rpow_le_one
    (abs_nonneg uIn) (huAbs.trans hU1) hpow))
  have hru := (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hrU (abs_nonneg _)).trans_eq
    (by ring)) hs0).trans huw
  have hr2 : (S.radius p)^2*s ≤ W := (by gcongr : (S.radius p)^2*s ≤ u^2*s).trans huw
  have hid (a : ℝ) : |p.1|^a*|p.2|^(-a-1) = V⁻¹*X^a :=
    (Prio7.rr63Dc2_similarityWeightIdentities (s := a) hpU.ne hpV.ne).2.2.2
  have hφv' : |partialV D S.phi p| ≤ A/V*h := by
    have H := (Prio7.rr63Dc2_similarityWeightIdentities (s := c^2) hpU.ne hpV.ne).1
    rw [H] at hφv
    exact hφv.trans (by
      change A*(V⁻¹*h) ≤ _
      calc _ ≤ A*(V⁻¹*h) := by gcongr
           _ = _ := by ring)
  have hφvv' : |partialV D (partialV D S.phi) p| ≤ A*(V⁻¹^2*h+S.radius p/V*s) := by
    have H : |partialV D (partialV D S.phi) p| ≤ A*
        (|p.1|^(-1/2:ℝ)*|p.2|^(-3/2:ℝ)+S.radius p*(|p.1|^(c^2)*|p.2|^(-c^2-1))) :=
      hφvv.trans_eq (by ring)
    rw [(Prio7.rr63Dc2_similarityWeightIdentities (s := c^2) hpU.ne hpV.ne).2.1,
      hid (c^2)] at H
    exact H.trans (by
      calc _ ≤ A*(V⁻¹^2*h+S.radius p*(V⁻¹*s)) := by gcongr
           _ = _ := by ring)
  let gD := fun q => S.OmegaSq q/partialV D S.radius q
  have hradB : ContDiffOn ℝ 3 S.radius S.domain := S.solution.2.2.2.1.of_le (by norm_num)
  have hradE : ContDiffOn ℝ 3 S.radiusEps D := hsE.2.2.2.1.of_le (by norm_num)
  have hV0d : ∀ q ∈ D, 0 < partialV D S.radius q := fun q hq =>
    (by norm_num : (0:ℝ) < 1/2).trans_le (hBg q hq).2.2.2.2.2.2.1
  have hV0e : ∀ q ∈ D, 0 < partialV D S.radiusEps q :=
    rrF1D_epsilonOutgoing hL.le hce (uEps_neg he0) S hdomE rfl hdE
  have hpB : (1/4:ℝ) ≤ partialV D S.radius p :=
    (by norm_num : (1/4:ℝ) ≤ 1/2).trans (hBg p hp).2.2.2.2.2.2.1
  have hpE : (1/4:ℝ) ≤ partialV D S.radiusEps p :=
    (HR c hc uIn (liftU hUR') eps (liftE heR') S hdomB hdomE hdB hdE p hp).2.2.1.1
  have hRadV : |partialV D (partialV D S.radius) p| ≤ A*S.radius p*X*s := by
    apply hRvV.trans
    change A*S.radius p*X^(c^2+1) ≤ _
    rw [Real.rpow_add hX0,Real.rpow_one]
    exact le_of_eq (by ring)
  obtain ⟨hGreg,hGpos,hGbound⟩ := HG c uIn hc hu.2 (huAbs.trans hUG') S.OmegaSq S.radius S.phi
    (hdomB ▸ S.solution) (hdomB ▸ hdB)
  rw [← hdomB] at hGreg hGpos hGbound
  have hgEq : EqOn gD g D := by
    intro q hq
    dsimp [gD,g]
    rw [Model2.partialV_subset hsub hsE.2.1 hq
      (hradB.differentiableOn (by norm_num) q (hsub hq))]
  have hV0b : ∀ q ∈ S.domain, 0 < partialV S.domain S.radius q := by
    intro q hq
    by_contra! hbad
    exact (div_nonpos_of_nonneg_of_nonpos (S.solution.2.2.2.2.2.1 q hq).le hbad).not_gt
      (hGpos q hq)
  have hGDreg : ContDiffOn ℝ 2 gD D :=
    ((hGreg.of_le (by norm_num)).mono hsub).congr hgEq
  have hgSize : |gD p| ≤ G0*s := by rw [hgEq hp]; exact (hGbound p (hsub hp)).1
  obtain ⟨hlog1,hlog2⟩ := rr63Dc2E2_backgroundLogOnDomain hsB hV0d hp hr hrU hV0 hX0 huX
    hh0 hh1 hh2 hs0 hA0 hW.le hr2 hpB hφv' hφvv' hRadV
  have hL1 : 4*A^2 ≤ BL := le_add_of_nonneg_right (by positivity)
  have hL2 : 9*A^2+8*A^2*W+16*A^3*W ≤ BL := le_add_of_nonneg_left (by positivity)
  obtain ⟨hgV,hgVV⟩ := rr63Dc2E2_gammaJetsOfLog hsE.2.1 hGDreg
    (fun q hq => (hgEq hq).symm ▸ hGpos q (hsub hq)) hp hG00 hs0 hgSize
    (hlog1.trans (div_le_div_of_nonneg_right hL1 hV0.le))
    (hlog2.trans (div_le_div_of_nonneg_right hL2 (sq_nonneg V)))
  have hgV' : |partialV D gD p| ≤ F*s/V := hgV.trans (by gcongr)
  have hgVV' : |partialV D (partialV D gD) p| ≤ F*s/V^2 := hgVV.trans (by gcongr)
  have hgEV := (HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE p hp).2
  have hgeV : |partialV D ge p| ≤ F*s/V*Q := by
    change |partialV D ge p| ≤ M/V*X^(c^2+theta) at hgEV
    rw [Real.rpow_add hX0] at hgEV
    calc _ ≤ F/V*(s*Q) := hgEV.trans (by gcongr)
         _ = _ := by ring
  let dg := fun q => ge q-gD q
  have eD1 : EqOn (fun q => ge q-g q) dg D := fun q hq => by dsimp [dg]; rw [hgEq hq]
  have hΓ1 := (H1 c hc uIn (liftU hU1') eps (liftE he1') S hdomB hdomE hdB hdE p hp).2
  change |partialV D (fun q => ge q-g q) p| ≤ E1*eps*V⁻¹*X^(c^2+theta) at hΓ1
  rw [partialV_congr eD1 hp,Real.rpow_add hX0] at hΓ1
  have hGamma1 : |partialV D dg p| ≤ F*eps*s/V*Q₄ := by
    have HQ : Q ≤ Q₄ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [ht0])
    calc _ ≤ E1*eps*s/V*Q := hΓ1.trans_eq (by ring)
         _ ≤ _ := by gcongr
  have hΓ2 := H2 c hc uIn (liftU hU2') eps (liftE he2') S hdomB hdomE hdB hdE p hp
  have hGamma2 : |partialV D (partialV D dg) p| ≤ F*eps*j^3*s/V^2*Q₄ := by
    change |partialV D (partialV D dg) p| ≤ E2*eps*j^3/V^2*X^(c^2+4*theta) at hΓ2
    rw [Real.rpow_add hX0] at hΓ2
    calc _ ≤ F*eps*j^3/V^2*(s*Q₄) := hΓ2.trans (by gcongr)
         _ = _ := by ring
  let dr := radiusDifference S.radius S.radiusEps
  have hDR1 := (HK c hc uIn (liftU hUK') eps (liftE heK') S hdomB hdomE hdB hdE p hp).2.2.1
  have hDR2 := (HJ c hc uIn (liftU hUJ') eps (liftE heJ') S hdomB hdomE hdB hdE p hp).2.2.2.2.1
  have hdR₁ : |partialV D dr p| ≤ F*eps*(S.radius p)^2*s*Q := by
    change |partialV D dr p| ≤ K*eps*(S.radius p)^2*X^(c^2+theta) at hDR1
    rw [Real.rpow_add hX0] at hDR1
    calc _ ≤ F*eps*(S.radius p)^2*(s*Q) := hDR1.trans (by gcongr)
         _ = _ := by ring
  have hdR₂ : |partialV D (partialV D dr) p| ≤ F*eps*j*S.radius p*X*s*Q := by
    change |partialV D (partialV D dr) p| ≤ J*eps*j*S.radius p*X^(c^2+1+theta) at hDR2
    rw [Real.rpow_add hX0 (c^2+1),Real.rpow_add hX0 (c^2) 1,Real.rpow_one] at hDR2
    calc _ ≤ F*eps*j*S.radius p*((s*X)*Q) := hDR2.trans (by gcongr)
         _ = _ := by ring
  have hXsmall : S.radius p*X*s ≤ W/V := by
    apply (le_div_iff₀ hV0).2
    calc _ = S.radius p*(X*V)*s := by ring
         _ ≤ _ := hXu.symm ▸ hru
  have HQ : Q ≤ Q₄ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [ht0])
  have HQ₂ : Q^2 ≤ Q₄ := by
    dsimp only [Q,Q₄]
    rw [← Real.rpow_two,← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [ht0])
  have hMaj := rr63Dc2Cons_gammaSecondMajorants hr hV0 hX0.le hs0 (zero_le_one.trans hQ1)
    HQ HQ₂ hInv he0.le hF0 hW.le hr2 hXsmall hgV' hgeV hgVV' hGamma1 hGamma2 hdR₁ hdR₂
    (hRadV.trans (by gcongr))
  have hGeo := epsilonRegion_compact_slices uIn (uEps eps) c L eps
  rw [← hdomE] at hGeo
  have hGEr : ContDiffOn ℝ 2 ge D := ((Gt36.gt36_forward_regularity hsE hV0e).2.1.of_le (by norm_num))
  have hInvB := rr63Dc2Cons_backgroundInverseC3
    (show 0 ≤ c^2+2 by positivity) (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num))
    (hdomB ▸ S.solution.2.1) (hdomB ▸ hradB) (hdomB ▸ hV0b)
  rw [← hdomB] at hInvB
  have eGB := rr63Dc2Cons_backgroundRepresentative hsub S.solution.2.1 hsE.2.1
    (hradB.of_le (by norm_num)) (hGreg.of_le (by norm_num)) hgEq hV0b hInvB.1
    (hInvB.2.of_le (by norm_num)) hp
  have eGE := rr63Dc2Cons_secondPullback hsE.2.1 hGeo.1 hGeo.2 hradE hGEr hV0e hp
  change partialV B (partialV B GB) (chart p) = _ at eGB
  change partialV BE (partialV BE GE) (chartE p) = _ at eGE
  rw [eGB,eGE]
  have hBound := rr63Dc2Cons_secondRadialBound S.radius S.radiusEps gD ge 1 p hpB hpE
  simp only [one_mul] at hBound
  have eR₁ : EqOn (partialV D dr)
      (fun q => partialV D S.radiusEps q-partialV D S.radius q) D :=
    fun q hq => partialV_sub (hsE.2.1 q hq) (hradE.differentiableOn (by norm_num) q hq)
      ((hradB.mono hsub).differentiableOn (by norm_num) q hq)
  have eR₁p : partialV D dr p = partialV D S.radiusEps p-partialV D S.radius p := eR₁ hp
  have hrB₂ : ContDiffOn ℝ 2 S.radius D := (hradB.of_le (by norm_num)).mono hsub
  have eR₂ : partialV D (partialV D dr) p =
      partialV D (partialV D S.radiusEps) p-partialV D (partialV D S.radius) p := by
    rw [partialV_congr eR₁ hp,partialV_sub (hsE.2.1 p hp)
      (differentiableWithinAt_partialV (hradE.of_le (by norm_num)) hsE.2.1 hp)
      (differentiableWithinAt_partialV hrB₂ hsE.2.1 hp)]
  have eG₁ : EqOn (partialV D dg) (fun q => partialV D ge q-partialV D gD q) D :=
    fun q hq => partialV_sub (hsE.2.1 q hq) (hGEr.differentiableOn (by norm_num) q hq)
      (hGDreg.differentiableOn (by norm_num) q hq)
  have eG₁p : partialV D dg p = partialV D ge p-partialV D gD p := eG₁ hp
  have eG₂ : partialV D (partialV D dg) p =
      partialV D (partialV D ge) p-partialV D (partialV D gD) p := by
    rw [partialV_congr eG₁ hp,partialV_sub (hsE.2.1 p hp)
      (differentiableWithinAt_partialV hGEr hsE.2.1 hp)
      (differentiableWithinAt_partialV hGDreg hsE.2.1 hp)]
  rw [← eR₁p,← eR₂,← eG₁p,← eG₂] at hBound
  have hResult := hBound.trans hMaj
  change _ ≤ C*(eps*j^3*s/V^2*Q₄) at hResult
  have hPow : s*Q₄ = X^(c^2+4*theta) := (Real.rpow_add hX0 _ _).symm
  exact hResult.trans_eq ((gammaWeightFactors C eps j s Q₄ V).trans
    (congrArg (fun w => C*eps*j^3/V^2*w) hPow))

end CriticalCollapse.RrChainB
