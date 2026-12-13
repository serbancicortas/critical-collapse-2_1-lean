module

public import CriticalCollapse.Proofs.RiEps.HigherFourthRadiusOnSource
public import CriticalCollapse.Proofs.RiEps.HigherMixedRadiusOnSource
public import CriticalCollapse.Proofs.RiEps.BondiInitialFullRange

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem

/-- Graph node RIE-HU (RIEOPEN-CLOSE §§1.4, 3.1–3.9): the epsilon side
of U1–U11 holds under one intrinsic cutoff and a common coefficient.
The literal epsilon range follows from the cone cutoff. -/
theorem rieHU_epsilonIncomingRows_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let l := fun q => Real.log (S.OmegaEpsSq q)
      let r := S.radiusEps
      let f := S.phiEps
      let g := fun q => S.OmegaEpsSq q/partialV D r q
      let h := fun q => Real.log (g q)
      ∀ p ∈ D,
        let u := |p.1|
        let v := |p.2|
        let X := |p.1/p.2|
        |partialU D l p| ≤ C/u ∧
        |partialU D (partialU D r) p| ≤ C*min (r p*X^(c^2)) u ∧
        |partialU D (partialU D f) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D (partialV D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        r p*|partialU D (partialU D (partialV D f)) p| ≤ C/u^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D l) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D l)) p| ≤ C/(u^2*v) ∧
        |partialU D (partialU D (partialU D r)) p| ≤ C*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D (partialV D r))) p| ≤ C*X^(c^2)/u*(1+Real.log X) ∧
        |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C*X^(c^2)/v ∧
        |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C*X^(c^2+1)/v ∧
        |partialU D (partialU D (partialU D f)) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D (partialU D (partialU D l)) p| ≤ C/u^3*X ∧
        |partialU D (partialU D (partialU D (partialU D r))) p| ≤ C/u^3*X^(3/2:ℝ) ∧
        |partialU D h p| ≤ C/u ∧
        |partialU D (partialU D h) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D h)) p| ≤ C/u^3*X ∧
        |partialU D (partialV D h) p| ≤ C/(u*v) ∧
        |partialU D g p| ≤ C*X^(c^2)/u ∧
        |partialU D (partialU D g) p| ≤ C*X^(c^2)/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D g)) p| ≤ C*X^(c^2)/u^3*X ∧
        |partialU D (partialU D (partialV D g)) p| ≤ C*X^(c^2)/(u^2*v)*X := by
  obtain ⟨A,hA,UA,hUA,eA,heA,HA⟩ := rieHU_lapseFirst_radiusSecond_onSource hn hL heta
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rieHU_secondScalar_onSource hn hL heta
  obtain ⟨E,hE,UE,hUE,eE,heE,HE⟩ := rieHU_mixedThirdScalar_onSource hn hL heta
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieHU_secondLapse_onSource hn hL heta
  obtain ⟨G,hG,UG,hUG,eG,heG,HG⟩ := rieHU_thirdRadius_onSource hn hL heta
  obtain ⟨J,hJ,UJ,hUJ,eJ,heJ,HJ⟩ := rieHU_mixedFourthRadius_onSource hn hL heta
  obtain ⟨K,hK,UK,hUK,eK,heK,HK⟩ := rieHU_thirdScalar_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rieHU_thirdLapse_onSource hn hL heta
  obtain ⟨P,hP,UP,hUP,eP,heP,HP⟩ := rieHU_fourthRadius_onSource hn hL heta
  obtain ⟨Q,hQ,UQ,hUQ,eQ,heQ,HQ⟩ := rieHU_gammaIncoming_onSource hn hL heta
  let u0 := min UA (min UB (min UE (min UF (min UG (min UJ (min UK (min UM (min UP UQ))))))))
  let e := min eA (min eB (min eE (min eF (min eG (min eJ (min eK (min eM (min eP eQ))))))))
  have he0 : 0 < e := lt_min heA.1 (lt_min heB.1 (lt_min heE.1 (lt_min heF.1 (lt_min heG.1 (lt_min heJ.1 (lt_min heK.1 (lt_min heM.1 (lt_min heP.1 heQ.1))))))))
  obtain ⟨T,hT,HT⟩ := epsilonCap_from_coneCutoff he0
  let U := min T u0
  let C := A+B+E+F+G+J+K+M+P+Q
  have hAC : A ≤ C := by dsimp [C]; linarith only [hB,hE,hF,hG,hJ,hK,hM,hP,hQ]
  have hBC : B ≤ C := by dsimp [C]; linarith only [hA,hE,hF,hG,hJ,hK,hM,hP,hQ]
  have hEC : E ≤ C := by dsimp [C]; linarith only [hA,hB,hF,hG,hJ,hK,hM,hP,hQ]
  have hFC : F ≤ C := by dsimp [C]; linarith only [hA,hB,hE,hG,hJ,hK,hM,hP,hQ]
  have hGC : G ≤ C := by dsimp [C]; linarith only [hA,hB,hE,hF,hJ,hK,hM,hP,hQ]
  have hJC : J ≤ C := by dsimp [C]; linarith only [hA,hB,hE,hF,hG,hK,hM,hP,hQ]
  have hKC : K ≤ C := by dsimp [C]; linarith only [hA,hB,hE,hF,hG,hJ,hM,hP,hQ]
  have hMC : M ≤ C := by dsimp [C]; linarith only [hA,hB,hE,hF,hG,hJ,hK,hP,hQ]
  have hPC : P ≤ C := by dsimp [C]; linarith only [hA,hB,hE,hF,hG,hJ,hK,hM,hQ]
  have hQC : Q ≤ C := by dsimp [C]; linarith only [hA,hB,hE,hF,hG,hJ,hK,hM,hP]
  refine ⟨C,by dsimp [C]; positivity,U,lt_min hT.1 (lt_min hUA (lt_min hUB (lt_min hUE (lt_min hUF (lt_min hUG (lt_min hUJ (lt_min hUK (lt_min hUM (lt_min hUP hUQ))))))))),?_⟩

  intro c hc uIn hu eps he S hDB hDE hdB hdE D l r f g h p hp u v X
  have hRange := HT uIn ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩ eps he
  have liftU {x : ℝ} (hx : u0 ≤ x) : uIn ∈ Ico (-x) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans hx)).trans hu.1,hu.2⟩
  have liftE {x : ℝ} (hx : e ≤ x) : eps ∈ Ioo 0 (min x (eps1 uIn)) :=
    ⟨hRange.1,hRange.2.trans_le (min_le_min_right _ hx)⟩
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have hc0 := (RrChainA.rrP_sourceParameterBounds hn hc).1
  have he16 := he.2.trans_le (min_le_left _ _)
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  have hu0 : 0 < u := abs_pos.mpr huP.ne
  have hv0 : 0 < v := abs_pos.mpr hvP.ne
  have hX : 1 ≤ X := by
    change 1 ≤ |p.1/p.2|
    rw [abs_div]
    apply (one_le_div hv0).2
    change |p.2| ≤ |p.1|
    rw [abs_of_neg hvP,abs_of_neg huP]
    exact neg_le_neg hpR.2.2.1
  have hLog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hr0 : 0 ≤ r p := (hdE.1 p hp).1
  have RA := HA c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have RB := HB c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have RE := HE c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have RF := HF c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have RG := HG c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have RJ := HJ c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have RK := HK c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have RM := HM c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have RP := HP c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have RQ := HQ c hc uIn (liftU (by simp [u0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  refine ⟨RA.1.trans (by gcongr),RA.2.trans (mul_le_mul_of_nonneg_right hAC (le_min (mul_nonneg hr0 (by positivity)) hu0.le)),
    RB.1.trans (by gcongr),RE.trans (by gcongr),RB.2.trans (by gcongr),
    RF.1.trans (by gcongr),RF.2.trans (by gcongr),RG.1.trans (by gcongr),
    RG.2.trans (by gcongr),RJ.1.trans (by gcongr),RJ.2.trans (by gcongr),
    RK.trans (by gcongr),RM.trans (by gcongr),RP.trans (by gcongr),
    RQ.1.trans (by gcongr),RQ.2.1.trans (by gcongr),RQ.2.2.1.trans (by gcongr),
    RQ.2.2.2.1.trans (by gcongr),RQ.2.2.2.2.1.trans (by gcongr),
    RQ.2.2.2.2.2.1.trans (by gcongr),RQ.2.2.2.2.2.2.1.trans (by gcongr),
    RQ.2.2.2.2.2.2.2.trans (by gcongr)⟩

end CriticalCollapse.RiEps
