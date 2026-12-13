module

public import CriticalCollapse.Proofs.RiEps.HigherSecondScalarOnSource
public import CriticalCollapse.Proofs.RiEps.LapseCentreJets

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.5, U5): the centre-normalized
second incoming lapse and its outgoing derivative on the prescribed
epsilon solution, with a logarithmic length loss in the pure row. -/
theorem rieHU_secondLapse_onSource {n : ℕ} {L eta : ℝ}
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
        |partialU D (partialU D (fun q => Real.log (S.OmegaEpsSq q))) p| ≤
          C/|p.1|^2*(1+Real.log |p.1/p.2|) ∧
        |partialU D (partialU D (partialV D (fun q => Real.log (S.OmegaEpsSq q)))) p| ≤
          C/(|p.1|^2*|p.2|) := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hL ht
  obtain ⟨N,hN,UN,hUN,eN,heN,HN⟩ := rieBC3_oneNullScalar_onSource hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieHU_lapseFirst_radiusSecond_onSource hn hL heta
  obtain ⟨P,hP,UP,hUP,eP,heP,HP⟩ := rieHU_secondScalar_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_centreGeometry hn hL
  let U0 := min UF (min UN (min UR (min UP (min UM (min UJ UO)))))
  let e := min eF (min eN (min eR (min eP eM)))
  let K := 1+F+N+P+M*R+|L/2|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKF : F ≤ K := by dsimp [K]; linarith only [hN,hP,mul_nonneg hM.le hR.le,abs_nonneg (L/2)]
  have hKN : N ≤ K := by dsimp [K]; linarith only [hF,hP,mul_nonneg hM.le hR.le,abs_nonneg (L/2)]
  have hKP : P ≤ K := by dsimp [K]; linarith only [hF,hN,mul_nonneg hM.le hR.le,abs_nonneg (L/2)]
  have hKM : M*R ≤ K := by dsimp [K]; linarith only [hF,hN,hP,abs_nonneg (L/2)]
  have hKL : |L/2| ≤ K := by dsimp [K]; linarith only [hF,hN,hP,mul_nonneg hM.le hR.le]
  have hKc : 1+|L/2| ≤ K := by dsimp [K]; linarith only [hF,hN,hP,mul_nonneg hM.le hR.le]
  have hK1 : (1:ℝ) ≤ K := by linarith only [hKc,abs_nonneg (L/2)]
  obtain ⟨C,hC,HT⟩ := lapse_secondU_weighted K hK
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C,hC,U0,lt_min hUF (lt_min hUN (lt_min hUR (lt_min hUP (lt_min hUM (lt_min hUJ.1 hUO.1))))),
    e,⟨lt_min heF.1 (lt_min heN.1 (lt_min heR.1 (lt_min heP.1 heM))),he16'⟩,?_⟩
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
  have hF' := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have hN' := HN c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hR' := HR c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hP' := HP c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hM' := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hJ := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hS := S.solutionEps
  have hce2 : (cEps c eps)^2 ≤ 1 := by
    change ((1-eps)*c)^2 ≤ 1
    rw [mul_pow]
    have hshrink : (1-eps)^2 ≤ (1:ℝ) := by nlinarith only [he.1,he16]
    exact (mul_le_mul_of_nonneg_right hshrink (sq_nonneg c)).trans (by rw [one_mul]; exact hc1.le)
  have hcv := logLapse_secondU_centre_logData (LocRi191.gtContU_solution_two hS)
    hdE hdiag huP (hdiagDiff p.1 hdiag) (hcl hdiag)
  have hcBound : |partialU D (partialU D (fun q => Real.log (S.OmegaEpsSq q))) (p.1,p.1)| ≤ K/(-p.1)^2 := by
    rw [hcv]
    have hab : 0 ≤ (cEps c eps)^2/(4*p.1^2)-L/2 :=
      sub_nonneg.mpr ((show L/2 ≤ 0 by linarith only [hL]).trans (by positivity))
    rw [abs_of_nonneg hab]
    have hUn : |p.1| ≤ 1 := (show |p.1| ≤ |uIn| by
      rw [abs_of_neg huP,abs_of_neg hu.2]; exact neg_le_neg hpR.1).trans hcut
    have hUn' : (-p.1)^2 ≤ 1 := by
      rw [abs_of_neg huP] at hUn
      nlinarith only [hUn,mul_nonneg (neg_nonneg.mpr huP.le) (sub_nonneg.mpr hUn)]
    apply (le_div_iff₀ (sq_pos_of_pos (neg_pos.mpr huP))).2
    have heq : ((cEps c eps)^2/(4*p.1^2)-L/2)*(-p.1)^2 =
        (cEps c eps)^2/4-(L/2)*(-p.1)^2 := by field_simp [huP.ne]
    rw [heq]
    have hlat := mul_le_mul_of_nonneg_left hUn' (show 0 ≤ -(L/2) by linarith only [hL])
    rw [abs_of_neg (show L/2 < 0 by linarith only [hL])] at hKc
    nlinarith only [hce2,hlat,hKc]
  have h := HT hS hcl hKL hpR.2.2.1 hvP hseg hcBound (by
      intro t ht'
      let q := (p.1,t)
      have hq : q ∈ D := hseg t ht'
      have ht0 := ht'.2.trans_lt hvP
      have htV : 0 < |t| := abs_pos.mpr ht0.ne
      let Y := |p.1/t|
      have hYeq : Y = -p.1/(-t) := by
        rw [show Y = |p.1|/|t| from abs_div _ _,abs_of_neg huP,abs_of_neg ht0]
      have hY : 1 ≤ Y := by rw [hYeq,one_le_div (neg_pos.mpr ht0)]; exact neg_le_neg ht'.1
      obtain ⟨_,_,hPRange,_,hO,_,_,_,_,_,_⟩ := hM' q hq
      have hfJ := (hJ.2.2.1 S.phiEps (by simp)).2 q hq
      have hnJ := hJ.2.2.2 q hq
      have hP0 : 0 < partialV D S.radiusEps q := (by norm_num : (0:ℝ) < 1/4).trans_le hPRange.1
      have hP1 : partialV D S.radiusEps q ≤ 1 := hPRange.2.trans (by norm_num)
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
      have hYpow : Y^(c^2) ≤ Y := by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hY hc1.le
      have hOu : |partialU D S.OmegaEpsSq q| ≤ K*Y/|p.1| := by
        have hPos := hS.2.2.2.2.2.1 q hq
        have hlog := GT03.partialU_log (hS.2.1 q hq)
          (hS.2.2.1.differentiableOn (by norm_num) q hq) hPos.ne'
        have eO : partialU D S.OmegaEpsSq q =
            S.OmegaEpsSq q*partialU D (fun y => Real.log (S.OmegaEpsSq y)) q := by
          rw [hlog]
          field_simp [hPos.ne']
          rfl
        rw [eO,abs_mul]
        have hR0 := (hR' q hq).1
        calc
          _ ≤ M*Y^(c^2)*(R/|p.1|) := mul_le_mul hO hR0 (abs_nonneg _) (by positivity)
          _ ≤ M*Y*(R/|p.1|) := by gcongr
          _ = (M*R)*Y/|p.1| := by ring
          _ ≤ _ := by gcongr
      have hNu' : |partialU D S.phiEps q| ≤ K/|p.1| :=
        hNu.trans (div_le_div_of_nonneg_right hKN hu0.le)
      have hV' := hVb'.trans (by gcongr : F/|p.1| *Y^(1/2:ℝ) ≤ K/|p.1| *Y^(1/2:ℝ))
      have hP' := (hP' q hq).1.trans
        (by gcongr : P/|p.1|^2*Y^(1/2:ℝ) ≤ K/|p.1|^2*Y^(1/2:ℝ))
      have hMix' := hMixed.trans
        (by gcongr : N/|p.1|^2*Y^(1/2:ℝ) ≤ K/|p.1|^2*Y^(1/2:ℝ))
      have hA : Y*|p.1|^2 ≤ K*Y := by
        have hu1 : |p.1| ≤ 1 := (show |p.1| ≤ |uIn| by
          rw [abs_of_neg huP,abs_of_neg hu.2]; exact neg_le_neg hpR.1).trans hcut
        calc
          _ ≤ Y*1^2 := by gcongr
          _ ≤ _ := by rw [one_pow,mul_one]; exact le_mul_of_one_le_left (zero_le_one.trans hY) hK1
      simpa only [q,D,abs_of_neg huP,hYeq] using
        (show _ ∧ _ ∧ _ ∧ _ ∧ ∃ A : ℝ, A*|p.1|^2 ≤ K*Y ∧
            |partialU D S.OmegaEpsSq q| ≤ K*A/|p.1| from
          ⟨hNu',hV',hP',hMix',Y,hA,hOu⟩))
  simpa only [Prod.eta,abs_of_neg huP,abs_of_neg hvP,hXeq] using h

end CriticalCollapse.RiEps
