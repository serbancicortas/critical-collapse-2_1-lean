module

public import CriticalCollapse.Proofs.RrChainB.E2RadiusQuotient
public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 Rrx294

/-- RR-63-DC2-E2 §4.4: the complete source C and DB contracts
and the epsilon radius bounds give the radius-quotient inputs for the
second logarithmic gamma derivative on the actual Region I domain. -/
theorem rr63Dc2E2_sourceRadiusQuotient {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let Qr := fun q => S.radiusEps q/partialV D S.radiusEps q-S.radius q/partialV D S.radius q
      ∀ p ∈ D,
        |Qr p| ≤ C*eps*((S.radius p)^2*|p.1|+(S.radius p)^3*|p.1/p.2|^(c^2+theta)) ∧
        |partialV D Qr p| ≤ C*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^theta := by
  obtain ⟨K,hK,UK,hUK,eK,heK,HK⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨A,hA,UA,hUA,_,HA⟩ := Prio7.rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_actualSmallWeight hn hL
  let U := min UK (min UB (min UM (min UA 1)))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eK (min eB (min eM (min (1/16:ℝ) eP)))
  let F := K+B+M+A
  let C := 1+20*F+(16*F^2+16*F+128*F^2*W)*W
  have hA0 := zero_le_one.trans hA
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hKF : K ≤ F := by dsimp [F]; linarith only [hB,hM,hA0]
  have hBF : B ≤ F := by dsimp [F]; linarith only [hK,hM,hA0]
  have hMF : M ≤ F := by dsimp [F]; linarith only [hK,hB,hA0]
  have hAF : A ≤ F := by dsimp [F]; linarith only [hK,hB,hM]
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have ht0 := ht.1
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one (by positivity)).2 (by linarith only [hnR]))
  have hInv := (one_le_inv₀ ht0).mpr ht1
  refine ⟨C,by dsimp [C]; positivity,U,lt_min hUK (lt_min hUB (lt_min hUM (lt_min hUA one_pos))),
    e,lt_min heK (lt_min heB (lt_min heM (lt_min (by norm_num) (by dsimp [eP]; positivity)))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D Qr p hp
  have Huc : U ≤ UK ∧ U ≤ UB ∧ U ≤ UM ∧ U ≤ UA ∧ U ≤ 1 := by simp [U,min_le_iff]
  obtain ⟨hUK',hUB',hUM',hUA',hU1⟩ := Huc
  have Hec : e ≤ eK ∧ e ≤ eB ∧ e ≤ eM ∧ e ≤ 1/16 ∧ e ≤ eP := by simp [e,min_le_iff]
  obtain ⟨heK',heB',heM',he16',heP'⟩ := Hec
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he0 := he.1
  have he16 := he.2.le.trans ((min_le_left _ _).trans he16')
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he0.le he16).2.2.2.1])
  have hsub : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he0 he16 hu1
      (he.2.le.trans ((min_le_left _ _).trans heP'))
  have hsE := S.solutionEps
  have hsB := Model2.isDoubleNullSolution_mono S.solution hsub hsE.2.1
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hpu := hpR.2.1.trans_lt (uEps_neg he0)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  let X := |p.1/p.2|
  let r := S.radius p
  have hv0 := abs_pos.mpr hpv.ne
  have hX0 : 0 ≤ X := abs_nonneg _
  have hXeq : X*|p.2| = |p.1| := by dsimp [X]; rw [abs_div,div_mul_cancel₀ _ hv0.ne']
  have huAbs : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [hu1]
  have hUp : |p.1| ≤ 1 := by rw [abs_of_neg hpu]; linarith only [hu1,hpR.1]
  obtain ⟨_,_,hcV,_,hcR⟩ := HK c hc uIn (liftU hUK') eps (liftE heK') S hdomB hdomE hdB hdE p hp
  have hdb := (HB c hc uIn (liftU hUB') eps (liftE heB') S hdomB hdomE hdB hdE p hp).2.2.2.2.1
  obtain ⟨_,_,hRV,_,_,_,_,_,_,hRVV,_⟩ := HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE p hp
  obtain ⟨_,_,_,_,hr0,hrU,hRvB,_,_,_,_,hRvvB,_⟩ := HA U e hUA' he16' heP' c hc uIn hu eps he S hdomB hdomE hdB p hp
  have hsmall := HW c eps uIn hc he0 he16 hu1 p hpR |p.1| (abs_nonneg _) le_rfl
  have hsW : |p.1|^2*X^(c^2) ≤ W := hsmall.trans
    (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) huAbs
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)])))
  have hrW : r*|p.1| *X^(c^2) ≤ W :=
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hrU (abs_nonneg _)).trans_eq
      (by ring)) (Real.rpow_nonneg hX0 _)).trans hsW
  have hrW2 : r^2*X^(c^2) ≤ W := (by gcongr : r^2*X^(c^2) ≤ _).trans hsW
  have hXpos : 0 < X := abs_pos.mpr (div_ne_zero hpu.ne hpv.ne)
  have hweight : X^(c^2+1+theta) = X*X^(c^2)*X^theta := by
    rw [Real.rpow_add hXpos,Real.rpow_add hXpos,Real.rpow_one]
    ring
  have hvvR : |partialV D (partialV D S.radiusEps) p| ≤ F*theta⁻¹*r*X*X^(c^2)*X^theta := by
    apply hRVV.trans
    rw [hweight]
    calc
      _ ≤ (F*theta⁻¹)*r*(X*X^(c^2)*X^theta) := by
        gcongr
        exact hMF.trans (le_mul_of_one_le_right hF hInv)
      _ = _ := by ring
  have hvvB : |partialV D (partialV D S.radius) p| ≤ F*r*X*X^(c^2) := by
    apply hRvvB.trans
    rw [Real.rpow_add hXpos,Real.rpow_one]
    calc
      _ ≤ F*r*(X^(c^2)*X) := by gcongr
      _ = _ := by ring
  have hvvD : |partialV D (partialV D (radiusDifference S.radius S.radiusEps)) p| ≤
      F*eps*theta⁻¹*r*X*X^(c^2)*X^theta := by
    apply hdb.trans
    rw [hweight]
    calc
      _ ≤ F*eps*theta⁻¹*r*(X*X^(c^2)*X^theta) := by gcongr
      _ = _ := by ring
  have hvD : |partialV D (radiusDifference S.radius S.radiusEps) p| ≤
      F*eps*r^2*X^(c^2)*X^theta := by
    apply hcV.trans
    rw [Real.rpow_add hXpos]
    calc
      _ ≤ F*eps*r^2*(X^(c^2)*X^theta) := by gcongr
      _ = _ := by ring
  have hVeq : EqOn (partialV D (radiusDifference S.radius S.radiusEps))
      (fun q => partialV D S.radiusEps q-partialV D S.radius q) D :=
    fun q hq => partialV_sub (hsE.2.1 q hq)
      (hsE.2.2.2.1.differentiableOn (by norm_num) q hq)
      (hsB.2.2.2.1.differentiableOn (by norm_num) q hq)
  have hr3 : ContDiffOn ℝ 3 S.radius D := hsB.2.2.2.1.of_le (by norm_num)
  have hR3 : ContDiffOn ℝ 3 S.radiusEps D := hsE.2.2.2.1.of_le (by norm_num)
  have hvvEq : partialV D (partialV D (radiusDifference S.radius S.radiusEps)) p =
      partialV D (partialV D S.radiusEps) p-partialV D (partialV D S.radius) p := by
    rw [partialV_congr hVeq hp,partialV_sub (hsE.2.1 p hp)
      (differentiableWithinAt_partialV (hR3.of_le (by norm_num)) hsE.2.1 hp)
      (differentiableWithinAt_partialV (hr3.of_le (by norm_num)) hsB.2.1 hp)]
  have h1 : (1/4:ℝ) ≤ partialV D S.radius p := (by norm_num : (1/4:ℝ) ≤ 1/2).trans hRvB
  have hdr : |S.radiusEps p-r| ≤ F*eps*r^2*|p.1| := hcR.trans (by gcongr)
  have hvEq' : partialV D (radiusDifference S.radius S.radiusEps) p =
     partialV D S.radiusEps p-partialV D S.radius p := hVeq hp
  have hQ := rr63Dc2E2_weightedRadiusQuotient hr0 hrU hUp hv0 hX0 hXeq
    (Real.rpow_nonneg hX0 _) (Real.rpow_nonneg hX0 _) hInv he0.le hW.le hF h1 hRV.1
    hrW hrW2 hdr (by rw [← hvEq']; exact hvD) (by rw [← hvvEq]; exact hvvD) hvvB hvvR
  have hCoeff0 : 20*F ≤ C := by dsimp [C]; nlinarith only [show 0 ≤ (16*F^2+16*F+128*F^2*W)*W by positivity]
  have hCoeff1 : (16*F^2+16*F+128*F^2*W)*W ≤ C := by dsimp [C]; linarith only [hF]
  have hp0 : partialV D S.radius p ≠ 0 := ne_of_gt (by linarith only [h1])
  have hP0 : partialV D S.radiusEps p ≠ 0 := ne_of_gt (by linarith only [hRV.1])
  have hId := rr63Dc2E2_radiusQuotientDerivative hsE.2.1 hp
    (hR3.of_le (by norm_num)) (hr3.of_le (by norm_num)) hp0 hP0
  change partialV D Qr p = _ at hId
  rw [hId,abs_neg]
  refine ⟨hQ.1.trans ?_,hQ.2.trans ?_⟩
  · have hd : X^(c^2+theta) = X^(c^2)*X^theta := Real.rpow_add hXpos _ _
    rw [hd]
    calc
      _ = 20*F*eps*(r^2*|p.1|+r^3*(X^(c^2)*X^theta)) := by ring
      _ ≤ _ := by gcongr
  · gcongr

end CriticalCollapse.RrChainB
