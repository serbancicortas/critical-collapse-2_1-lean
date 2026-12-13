module

public import CriticalCollapse.Proofs.RiEps.HigherThirdLapseOnSource
public import CriticalCollapse.Proofs.RiEps.RadiusPureFourthWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U9): the fourth pure
incoming radius derivative on the prescribed epsilon solution. -/
theorem rieHU_fourthRadius_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D,
        |partialU D (partialU D (partialU D (partialU D S.radiusEps))) p| ≤
          C/|p.1|^3*|p.1/p.2|^(3/2:ℝ) := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨N,hN,UN,hUN,eN,heN,HN⟩ := rieBC3_oneNullScalar_onSource hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieHU_lapseFirst_radiusSecond_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨P,hP,UP,hUP,eP,heP,HP⟩ := rieHU_secondScalar_onSource hn hL heta
  obtain ⟨T,hT,UT,hUT,eT,heT,HT⟩ := rieHU_thirdRadius_onSource hn hL heta
  obtain ⟨A,hA,UA,hUA,eA,heA,HA⟩ := rieHU_thirdScalar_onSource hn hL heta
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rieHU_secondLapse_onSource hn hL heta
  obtain ⟨K,hK,UK,hUK,eK,heK,HK⟩ := rieHU_thirdLapse_onSource hn hL heta
  let U0 := min UN (min UR (min UM (min UJ (min UP (min UT (min UA (min UB UK)))))))
  let e := min eN (min eR (min eM (min eP (min eT (min eA (min eB eK))))))
  let J := 1+N+R+P+T+A+B+K
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hJ1 : 1 ≤ J := by dsimp [J]; linarith only [hN,hR,hP,hT,hA,hB,hK]
  have hJN : N ≤ J := by dsimp [J]; linarith only [hR,hP,hT,hA,hB,hK]
  have hJR : R ≤ J := by dsimp [J]; linarith only [hN,hP,hT,hA,hB,hK]
  have hJP : P ≤ J := by dsimp [J]; linarith only [hN,hR,hT,hA,hB,hK]
  have hJT : T ≤ J := by dsimp [J]; linarith only [hN,hR,hP,hA,hB,hK]
  have hJA : A ≤ J := by dsimp [J]; linarith only [hN,hR,hP,hT,hB,hK]
  have hJB : B ≤ J := by dsimp [J]; linarith only [hN,hR,hP,hT,hA,hK]
  have hJK : K ≤ J := by dsimp [J]; linarith only [hN,hR,hP,hT,hA,hB]
  obtain ⟨C,hC,HC⟩ := radiusFourthU_weighted J hJ
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heN.2
  refine ⟨C,hC,U0,lt_min hUN (lt_min hUR (lt_min hUM (lt_min hUJ.1 (lt_min hUP (lt_min hUT (lt_min hUA (lt_min hUB hUK))))))),
    e,⟨lt_min heN.1 (lt_min heR.1 (lt_min heM (lt_min heP.1 (lt_min heT.1 (lt_min heA.1 (lt_min heB.1 heK.1)))))),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D p hp
  have liftU {Z : ℝ} (h : U0 ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := (liftE he16').2.le.trans (min_le_left _ _)
  have huIn1 : -1 ≤ uIn := by
    have hcut := (show U0 ≤ UJ by simp [U0,min_le_iff]).trans hUJ.2
    linarith only [hu.1,hcut]
  have hcut : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [huIn1]
  have hc0 := (RrChainA.rrP_sourceParameterBounds hn hc).1
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have hR' := HR c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hP' := HP c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hM' := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hN' := HN c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have hChart := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hT' := HT c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hA' := HA c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hB' := HB c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hK' := HK c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hS := S.solutionEps
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  let u := |p.1|
  let X := |p.1/p.2|
  have hu0 : 0 < u := abs_pos.mpr huP.ne
  have hu1 : u ≤ 1 := (show |p.1| ≤ |uIn| by
    rw [abs_of_neg huP,abs_of_neg hu.2]; exact neg_le_neg hpR.1).trans hcut
  have hX : 1 ≤ X := by
    rw [show X = |p.1|/|p.2| from abs_div _ _,one_le_div (abs_pos.mpr hvP.ne),
      abs_of_neg huP,abs_of_neg hvP]
    exact neg_le_neg hpR.2.2.1
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hDE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have hz := (hdE.1 _ (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl
  have hrU : S.radiusEps p ≤ u := by
    have hh := (Prio7.r63b5_radiusFromOutgoing hS.2.1 (hS.2.2.2.1.of_le (by norm_num))
      hpR.2.2.1 hseg hz (fun t ht' => (hM' _ (hseg t ht')).2.2.1)).2
    change S.radiusEps p ≤ (3/4)*(p.2-p.1) at hh
    rw [show u = -p.1 from abs_of_neg huP]
    linarith only [hh,huP,hvP]
  have hSlope := (hM' p hp).2.2.2.1
  have hru : |partialU D S.radiusEps p| ≤ J := by
    rw [abs_of_nonpos (by linarith only [hSlope.1])]
    exact hSlope.2.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hJ1)
  have hruu := (hR' p hp).2.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le).trans
    (mul_le_mul_of_nonneg_right hJR hu0.le))
  have hLog : 1 + Real.log X ≤ X := by
    linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hX)]
  have hruuu := (hT' p hp).1.trans ((mul_le_mul_of_nonneg_left hLog hT.le).trans
    (mul_le_mul_of_nonneg_right hJT (zero_le_one.trans hX)))
  have hphi := (hN' p hp).1
  rw [(hChart.2.2.2 p hp).1] at hphi
  have hPhi := hphi.trans (div_le_div_of_nonneg_right hJN hu0.le)
  have hPhiUU := (hP' p hp).1.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hJP (by positivity)) (by positivity))
  have hPhiUUU := (hA' p hp).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hJA (by positivity)) (by positivity))
  have hL1 := (hR' p hp).1.trans (div_le_div_of_nonneg_right hJR hu0.le)
  have hL2 := (hB' p hp).1.trans ((mul_le_mul_of_nonneg_left hLog (by positivity)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hJB (by positivity)) (zero_le_one.trans hX)))
  have hL3 := (hK' p hp).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hJK (by positivity)) (zero_le_one.trans hX))
  exact HC hS hp hu0 hu1 hX (hdE.1 p hp).1 hrU hru hruu hruuu hPhi hPhiUU hPhiUUU hL1 hL2 hL3

end CriticalCollapse.RiEps
