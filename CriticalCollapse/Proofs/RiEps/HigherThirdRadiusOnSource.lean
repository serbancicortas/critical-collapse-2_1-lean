module

public import CriticalCollapse.Proofs.RiEps.HigherSecondLapseOnSource
public import CriticalCollapse.Proofs.RiEps.CentreThirdJets
public import CriticalCollapse.Proofs.RiEps.RadiusThirdUWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6, U6): the third incoming
radius and its outgoing derivative on the prescribed epsilon solution.
The exact third centre jet initializes the transport. -/
theorem rieHU_thirdRadius_onSource {n : ℕ} {L eta : ℝ}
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
        |partialU D (partialU D (partialU D S.radiusEps)) p| ≤
          C*(1+Real.log |p.1/p.2|) ∧
        |partialU D (partialU D (partialU D (partialV D S.radiusEps))) p| ≤
          C*|p.1/p.2|^(c^2)/|p.1| *(1+Real.log |p.1/p.2|) := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieHU_lapseFirst_radiusSecond_onSource hn hL heta
  obtain ⟨P,hP,UP,hUP,eP,heP,HP⟩ := rieHU_secondLapse_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_centreGeometry hn hL
  let U0 := min UR (min UP (min UM UO))
  let e := min eR (min eP eM)
  let K := M+R+P
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKM : M ≤ K := by dsimp [K]; linarith only [hR,hP]
  have hKR : R ≤ K := by dsimp [K]; linarith only [hM,hP]
  have hKP : P ≤ K := by dsimp [K]; linarith only [hM,hR]
  obtain ⟨J,hJ,HJ⟩ := squaredLapse_pureU_weighted K hK
  let B := K+J+1+|L/2|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBK : K ≤ B := by dsimp [B]; linarith only [hJ,abs_nonneg (L/2)]
  have hBJ : J ≤ B := by dsimp [B]; linarith only [hK,abs_nonneg (L/2)]
  have hBL : |L/2| ≤ B := by dsimp [B]; linarith only [hK,hJ]
  have hB1 : (1:ℝ) ≤ B := by dsimp [B]; linarith only [hK,hJ,abs_nonneg (L/2)]
  let s := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hs : s < 1 := (div_lt_one (by positivity)).2 (by linarith)
  obtain ⟨C,hC,HT⟩ := radius_thirdU_weighted B s hB hs
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heR.2
  refine ⟨C,hC,U0,lt_min hUR (lt_min hUP (lt_min hUM hUO.1)),
    e,⟨lt_min heR.1 (lt_min heP.1 heM),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D p hp
  have liftU {Z : ℝ} (h : U0 ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := (liftE he16').2.le.trans (min_le_left _ _)
  have huIn1 : -1 ≤ uIn := by
    have hcut := (show U0 ≤ UO by simp [U0,min_le_iff]).trans hUO.2
    linarith only [hu.1,hcut]
  have hcut : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [huIn1]
  have hc0 := (RrChainA.rrP_sourceParameterBounds hn hc).1
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  have hu0 := abs_pos.mpr huP.ne
  have hXeq : |p.1/p.2| = p.1/p.2 :=
    abs_of_pos (div_pos_of_neg_of_neg huP hvP)
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hDE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have hh := HO c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16')
  rw [← hDE] at hh
  obtain ⟨hcl,hdiagDiff⟩ := hh
  have hdiag := hseg p.1 ⟨le_rfl,hpR.2.2.1⟩
  have hR' := HR c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have hP' := HP c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hM' := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hS := S.solutionEps
  have hUn : |p.1| ≤ 1 := (show |p.1| ≤ |uIn| by
    rw [abs_of_neg huP,abs_of_neg hu.2]; exact neg_le_neg hpR.1).trans hcut
  have hcBound : |partialU D (partialU D (partialU D S.radiusEps)) (p.1,p.1)| ≤ B := by
    rw [radius_thirdU_centre hS hdE hdiagDiff hcl hdiag]
    refine le_trans ?_ hBL
    rw [abs_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [abs_nonneg L]
  have h := HT hS hcl hBL hpR.2.2.1 hvP (by simpa only [abs_of_neg huP] using hUn)
    hseg hcBound (by
      intro t ht'
      let q := (p.1,t)
      have hq : q ∈ D := hseg t ht'
      have ht0 := ht'.2.trans_lt hvP
      let Y := -p.1/(-t)
      have hYeq : |q.1/q.2| = Y := by
        change |p.1/t| = Y
        rw [abs_div,abs_of_neg huP,abs_of_neg ht0]
      have hY : 1 ≤ Y := (one_le_div (neg_pos.mpr ht0)).2 (neg_le_neg ht'.1)
      have hlog : 0 ≤ 1+Real.log Y := by linarith only [Real.log_nonneg hY]
      obtain ⟨_,_,_,hQ,hO,_,_,_,_,_,_⟩ := hM' q hq
      have hOl : |S.OmegaEpsSq q| ≤ K*Y^s := by
        rw [hYeq,hc] at hO
        exact hO.trans (mul_le_mul_of_nonneg_right hKM (by positivity))
      have hL1 := (hR' q hq).1.trans (div_le_div_of_nonneg_right hKR (by positivity))
      have hL2 : |partialU D (partialU D (fun q => Real.log (S.OmegaEpsSq q))) q| ≤
          K/|p.1|^2*(1+Real.log Y) := by
        refine (hP' q hq).1.trans ?_
        rw [hYeq]
        change P/|p.1|^2*(1+Real.log Y) ≤ _
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKP (sq_nonneg _)) hlog
      have hOmega := HJ hS.2.1 (hS.2.2.1.of_le (by norm_num)) hS.2.2.2.2.2.1 hq hu0 hY
        (s := s) hOl hL1 hL2
      have hseg' (z : ℝ) (hz : z ∈ Icc p.1 t) : (p.1,z) ∈ D :=
        hseg z ⟨hz.1,hz.2.trans ht'.2⟩
      have hr0 := (hdE.1 q hq).1
      have hrU : S.radiusEps q ≤ |p.1| := by
        have hz := (hdE.1 _ hdiag).2.mpr rfl
        have hh := (Prio7.r63b5_radiusFromOutgoing hS.2.1
          (hS.2.2.2.1.of_le (by norm_num)) ht'.1 hseg' hz
          (fun z hz => (hM' _ (hseg' z hz)).2.2.1)).2
        rw [abs_of_neg huP]
        change S.radiusEps q ≤ (3/4)*(t-p.1) at hh
        linarith only [hh,ht0,huP]
      have hru : |partialU D S.radiusEps q| ≤ B := by
        have hnonpos : partialU D S.radiusEps q ≤ 0 := by linarith only [hQ.1]
        rw [abs_of_nonpos hnonpos]
        exact hQ.2.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hB1)
      have hruu : |partialU D (partialU D S.radiusEps) q| ≤ B*|p.1| :=
        (hR' q hq).2.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le).trans
          (mul_le_mul_of_nonneg_right (hKR.trans hBK) hu0.le))
      exact ⟨hr0,by simpa only [abs_of_neg huP] using hrU,hOl.trans (by gcongr),
        by
          change |partialU D S.OmegaEpsSq q| ≤ B*Y^s/(-p.1)
          rw [← abs_of_neg huP]
          exact hOmega.1.trans (by gcongr),
        by
          change |partialU D (partialU D S.OmegaEpsSq) q| ≤ B*Y^s/(-p.1)^2*(1+Real.log Y)
          rw [← abs_of_neg huP]
          exact hOmega.2.trans (by gcongr),hru,
        by simpa only [abs_of_neg huP] using hruu⟩)
  have hRatio : -p.1/(-p.2) = p.1/p.2 := neg_div_neg_eq _ _
  simpa only [Prod.eta,abs_of_neg huP,hXeq,hRatio,hc] using h

end CriticalCollapse.RiEps
