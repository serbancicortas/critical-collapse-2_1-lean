module

public import CriticalCollapse.Proofs.Prio7.SourceOutgoingRadiusJets
public import CriticalCollapse.Proofs.Prio7.SourceForcingBound
public import CriticalCollapse.Proofs.Prio7.SourceMixedScalar
public import CriticalCollapse.Proofs.Prio7.IncomingRadiusRecovery

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe RrChainB

/-- Graph node RR-63-DC2, rows F1v, D2uv and D3r. The source forcing
majorant is applied to the complete first-radius bounds and the outgoing
radius transport. The mixed scalar estimate is taken from the full I2
source theorem with its original absorption threshold. -/
theorem rr63Dc2_sourceForcingMixedAndRadius {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0 : ℝ) 1) :
    let theta := eta/(40*(n : ℝ))
    ∃ C > 0, ∃ C2 > 0, ∃ uRR > 0, ∃ epsRR > 0,
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0 : ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let df := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      ∀ p ∈ D,
        |partialV D (scalarDifferenceForcing D S.radius S.radiusEps S.phi eps) p| ≤
          C*eps*theta⁻¹*S.radius p/|p.2| *|p.1/p.2|^(c^2+theta) ∧
        |partialU D (partialV D df) p| ≤ C*eps*theta⁻¹*S.radius p*
          |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) ∧
        |partialU D (partialV D (partialV D dr)) p| ≤
          C*eps*theta⁻¹*|p.1/p.2|^(c^2+1+theta) := by
  intro theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  have ht0 := ht.1
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one hden).2 (by linarith only [hnR]))
  have hti := (one_le_inv₀ ht.1).mpr ht1
  obtain ⟨BC,hBC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨BM,hBM,UM,hUM,eM,heM,HM⟩ := rr63Db_sourceMixedFromCBounds hn hL BC theta hBC.le ht
  obtain ⟨BR,hBR,UR,hUR,eR,heR,HR⟩ := rr63Db_sourceOutgoingRadiusJets hn hL ht
  obtain ⟨BF,hBF,UF,hUF,_,HF⟩ := rr63Dc2_sourceForcingBound_of_radiusInputs hn hL
  obtain ⟨UI,hUI,eI,heI,BI,hBI,C2,hC2,HI⟩ := rr63Dc2_sourceMixedScalar hn hL heta
  let U := min UC (min UM (min UR (min UF (min UI 1))))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eC (min eM (min eR (min eI (min (1/16) eP))))
  let K := 1+BC+BM+BR
  let C := 11*(BF+K)^2+BI+BR
  have hBF0 : 0 ≤ BF := zero_le_one.trans hBF
  have hK : 1 ≤ K := by dsimp [K]; linarith only [hBC,hBM,hBR]
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,C2,hC2,U,lt_min hUC (lt_min hUM (lt_min hUR (lt_min hUF (lt_min hUI one_pos)))),
    e,lt_min heC (lt_min heM (lt_min heR (lt_min heI (lt_min (by norm_num) (by dsimp [eP]; positivity))))),?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D df dr p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hUC' : U ≤ UC := min_le_left _ _
  have hUM' : U ≤ UM := (min_le_right _ _).trans (min_le_left _ _)
  have hUR' : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUF' : U ≤ UF := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hUI' : U ≤ UI := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hU1 : U ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have heC' : e ≤ eC := min_le_left _ _
  have heM' : e ≤ eM := (min_le_right _ _).trans (min_le_left _ _)
  have heR' : e ≤ eR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heI' : e ≤ eI := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have he16 : e ≤ 1/16 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have heP : e ≤ eP := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hBackground : D ⊆ S.domain := by
    obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1
      ((liftE he16).2.le.trans (min_le_left _ _)) (by linarith only [hu.1,hU1])
      ((liftE heP).2.le.trans (min_le_left _ _))
  have hCrows := HC c hc uIn (liftU hUC') eps (liftE heC') S hdomB hdomE hdB hdE
  have hMrows := HM c uIn eps hc (liftU hUM') (liftE heM') S hdomB hdomE hdB hdE (by
    intro q hq
    obtain ⟨_,hl,hv,_,hr⟩ := hCrows q hq
    have hqB : q ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hBackground hq
    have hq1 : |q.1| ≤ 1 := by rw [abs_of_neg hqB.2.1]; linarith only [hqB.1,hu.1,hU1]
    obtain ⟨_,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
    have htheta : theta ≤ (1-c^2)/20 := by
      have heq : 1/(40*(n:ℝ)) = (1-c^2)/20 := by rw [hc]; field_simp; ring
      exact ht.2.trans_eq heq
    have hexp : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
      nlinarith only [htheta,hc1,sq_nonneg (1-c^2)]
    exact ⟨hl.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (abs_nonneg _) hq1 hexp) (mul_nonneg hBC.le he.1.le)),hv,hr⟩)
  have hRrows := HR c hc uIn (liftU hUR') eps (liftE heR') S hdomB hdomE hdB hdE
  have hFrow := HF U e hUF' he16 heP K hK theta ⟨ht.1,ht1⟩ c hc uIn hu eps he
    S hdomB hdomE hdB (by
      intro q hq
      obtain ⟨_,_,hv,hu',hr⟩ := hCrows q hq
      have hm := hMrows q hq
      have hrr := (hRrows q hq).1
      have hrad := (hdB.1 q (hBackground hq)).1
      have hBC' : BC ≤ K := by dsimp [K]; linarith only [hBM,hBR]
      have hBM' : BM ≤ K := by dsimp [K]; linarith only [hBC,hBR]
      have hBR' : BR ≤ K := by dsimp [K]; linarith only [hBC,hBM]
      have hh : eps ≤ eps*theta⁻¹ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hti he.1.le
      have hb : BC*eps ≤ K*(eps*theta⁻¹) :=
        mul_le_mul hBC' hh he.1.le (zero_le_one.trans hK)
      have hm' : BM*eps*theta⁻¹ ≤ K*(eps*theta⁻¹) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBM' he.1.le)
          (inv_nonneg.mpr ht0.le)).trans_eq (by ring)
      have hr' : BR*eps*theta⁻¹ ≤ K*(eps*theta⁻¹) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBR' he.1.le)
          (inv_nonneg.mpr ht0.le)).trans_eq (by ring)
      refine ⟨hr.trans ?_,hv.trans ?_,hu'.trans ?_,hm.trans ?_,hrr.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hrad) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm' hrad) (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' hrad) (by positivity)) p hp
  have hIrow := HI c hc uIn (liftU hUI') hsmall eps (liftE heI') S hdomB hdomE hdB hdE p hp
  have hz := (hRrows p hp).2
  have hr := (hdB.1 p (hBackground hp)).1
  have hC1 : 11*(BF+K)^2 ≤ C := by dsimp only [C]; linarith only [hBI,hBR]
  have hC2' : BI ≤ C := by dsimp only [C]; linarith only [hBR,sq_nonneg (BF+K)]
  have hC3 : BR ≤ C := by dsimp only [C]; linarith only [hBI,sq_nonneg (BF+K)]
  have hbase {B : ℝ} (h : B ≤ C) : B*eps*theta⁻¹ ≤ C*eps*theta⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h he.1.le) (inv_nonneg.mpr ht0.le)
  refine ⟨hFrow.trans ?_,hIrow.trans ?_,hz.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbase hC1) hr) (abs_nonneg _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbase hC2') hr) (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (hbase hC3) (by positivity)

end CriticalCollapse.Prio7
