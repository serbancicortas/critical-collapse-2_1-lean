module

public import CriticalCollapse.Proofs.RiEps.HigherLapseRadiusOnSource
public import CriticalCollapse.Proofs.RiEps.BondiOneNullOnSource
public import CriticalCollapse.Proofs.RiEps.ScalarWeightedAudited

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.3): the epsilon U3 row and
its radius-weighted mixed third derivative on the prescribed solution,
with all the lower source rows supplied internally. -/
theorem rieHU_secondScalar_onSource {n : ℕ} {L eta : ℝ}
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
        |partialU D (partialU D S.phiEps) p| ≤ C/|p.1|^2*|p.1/p.2|^(1/2:ℝ) ∧
        S.radiusEps p*|partialU D (partialU D (partialV D S.phiEps)) p| ≤
          C/|p.1|^2*|p.1/p.2|^(1/2:ℝ) := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hL ht
  obtain ⟨N,hN,UN,hUN,eN,heN,HN⟩ := rieBC3_oneNullScalar_onSource hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieHU_lapseFirst_radiusSecond_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let U0 := min UF (min UN (min UR (min UM (min UJ UO))))
  let e := min eF (min eN (min eR eM))
  let K := 1+F+N+R+M+3*W
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKF : F ≤ K := by dsimp [K]; linarith only [hN,hR,hM,hW]
  have hKN : N ≤ K := by dsimp [K]; linarith only [hF,hR,hM,hW]
  have hKR : R ≤ K := by dsimp [K]; linarith only [hF,hN,hM,hW]
  have hKM : M ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hW]
  have hK1 : (1:ℝ) ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW]
  have hKW : 3*W ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM]
  obtain ⟨C,hC,HT⟩ := scalarWave_secondU_weighted_audited K hK
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C,hC,U0,lt_min hUF (lt_min hUN (lt_min hUR (lt_min hUM (lt_min hUJ.1 hUO.1)))),
    e,⟨lt_min heF.1 (lt_min heN.1 (lt_min heR.1 heM)),he16'⟩,?_⟩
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
  have hc1 := (RrChainA.rrP_sourceParameterBounds hn hc).2
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hgap : 0 ≤ 2-c^2*(c^2+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  have hu0 := abs_pos.mpr huP.ne
  have hv0 := abs_pos.mpr hvP.ne
  let X := |p.1/p.2|
  have hX : 1 ≤ X := by
    rw [show X = |p.1|/|p.2| from abs_div _ _,one_le_div hv0,abs_of_neg huP,abs_of_neg hvP]
    exact neg_le_neg hpR.2.2.1
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hDE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have hz := (hdE.1 _ (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl
  have hcl : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hDE]
    exact (HO c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16')).2.2
  have hF' := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have hN' := HN c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hR' := HR c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hM' := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hJ := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hS := S.solutionEps
  have h := HT hS.2.1 hcl (hS.2.2.2.1.of_le (by norm_num)) hS.2.2.2.2.1
    (fun q hq => by linarith only [(hS.2.2.2.2.2.2 q hq).1]) hpR.2.2.1 hu0 hX hseg hz (by
      intro t ht'
      let q := (p.1,t)
      have hq : q ∈ D := hseg t ht'
      have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hq
      have ht0 := ht'.2.trans_lt hvP
      have htV : 0 < |t| := abs_pos.mpr ht0.ne
      let Y := |p.1/t|
      have hYX : Y ≤ X := by
        rw [show Y = |p.1|/|t| from abs_div _ _,show X = |p.1|/|p.2| from abs_div _ _]
        apply div_le_div_of_nonneg_left hu0.le hv0
        rw [abs_of_neg ht0,abs_of_neg hvP]
        exact neg_le_neg ht'.2
      have hYX' := Real.rpow_le_rpow (abs_nonneg _) hYX (by norm_num : 0 ≤ (1/2:ℝ))
      obtain ⟨_,hr,hP,hQ,_,_,_,hUV,_,_,hB⟩ := hM' q hq
      let A := S.radius q*Y^(c^2)
      have hA0 : 0 ≤ A := by
        have hr0 := (hdE.1 q hq).1
        have hb0 : 0 ≤ S.radius q := by linarith only [hr0,hr]
        dsimp [A]; positivity
      have hgain : A*|p.1| ≤ W := by
        have hfull := HW c eps uIn (c^2) hc le_rfl hc1.le he.1 he16 huIn1 q hqR |p.1| hu0.le le_rfl
        calc
          A*|p.1| = S.radius q*(|p.1| *Y^(c^2)) := by dsimp [A]; ring
          _ ≤ |p.1| *(|p.1| *Y^(c^2)) := mul_le_mul_of_nonneg_right hB (by positivity)
          _ = |p.1|^2*Y^(c^2) := by ring
          _ ≤ W := hfull.trans (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hgap))
      have hruu : |partialU D (partialU D S.radiusEps) q| ≤ K*(3*A) := calc
        _ ≤ R*(S.radiusEps q*Y^(c^2)) := (hR' q hq).2.trans
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hR.le)
        _ ≤ R*((3*S.radius q)*Y^(c^2)) := by gcongr
        _ = R*(3*A) := by dsimp [A]; ring
        _ ≤ _ := by gcongr
      have hruv : |partialU D (partialV D S.radiusEps) q| ≤ K*(3*A) := hUV.trans (by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_right hKM hA0).trans
          (mul_le_mul_of_nonneg_left (by linarith only [hA0]) hK))
      have hqabs : |partialU D S.radiusEps q| ≤ K := by
        have hsign : partialU D S.radiusEps q ≤ 0 := by linarith only [hQ.1]
        rw [abs_of_nonpos hsign]
        exact hQ.2.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hK1)
      have hfJ := (hJ.2.2.1 S.phiEps (by simp)).2 q hq
      have hnJ := hJ.2.2.2 q hq
      have hP0 : 0 < partialV D S.radiusEps q := (by norm_num : (0:ℝ) < 1/4).trans_le hP.1
      have hP1 : partialV D S.radiusEps q ≤ 1 := hP.2.trans (by norm_num)
      obtain ⟨hNu,hNuv,_⟩ := hN' q hq
      rw [hnJ.1] at hNu
      have scalarWeight : |q.1*q.2|^(-1/2:ℝ) = 1/|p.1| *Y^(1/2:ℝ) := by
        rw [abs_mul,show Y = |p.1|/|t| from abs_div _ _,Real.div_rpow hu0.le htV.le,
          Real.mul_rpow hu0.le htV.le,show (-1/2:ℝ) = -(1/2:ℝ) by ring,
          Real.rpow_neg hu0.le,Real.rpow_neg htV.le]
        have hPow : (|p.1|^(1/2:ℝ))^2 = |p.1| := by
          rw [← Real.rpow_mul_natCast hu0.le]
          norm_num
        field_simp [hu0.ne',(Real.rpow_pos_of_pos hu0 (1/2:ℝ)).ne',
          (Real.rpow_pos_of_pos htV (1/2:ℝ)).ne']
        ring_nf
        rw [hPow]
      have hVb := (hF' q hq).trans_eq (show F*|q.1*q.2|^(-1/2:ℝ) =
        F/|p.1| *Y^(1/2:ℝ) by rw [scalarWeight]; ring)
      have hVb' : |partialV D S.phiEps q| ≤ F/|p.1| *Y^(1/2:ℝ) := by
        rw [hfJ.2.1,abs_div,abs_of_pos hP0] at hVb
        exact ((div_le_iff₀ hP0).mp hVb).trans (mul_le_of_le_one_right (by positivity) hP1)
      have hMixed : |partialU D (partialV D S.phiEps) q| ≤ N/|p.1|^2*Y^(1/2:ℝ) := by
        rw [hnJ.2.1,abs_div,abs_of_pos hP0] at hNuv
        rw [partialU_partialV_comm (hS.2.2.2.2.1.of_le (by norm_num)) hS.2.1 hq (hcl hq)]
        exact ((div_le_iff₀ hP0).mp hNuv).trans (mul_le_of_le_one_right (by positivity) hP1)
      refine ⟨hP.1,hP.2,hqabs,3*A,hruu,hruv,?_,?_,?_,?_⟩
      · calc
          _ = 3*(A*|p.1|) := by ring
          _ ≤ 3*W := by gcongr
          _ ≤ _ := hKW
      · exact hNu.trans (div_le_div_of_nonneg_right hKN hu0.le)
      · exact hVb'.trans (mul_le_mul (div_le_div_of_nonneg_right hKF hu0.le) hYX' (by positivity) (by positivity))
      · exact hMixed.trans (mul_le_mul (div_le_div_of_nonneg_right hKN (sq_nonneg _)) hYX' (by positivity) (by positivity)))
  simpa only [Prod.eta] using h

end CriticalCollapse.RiEps
