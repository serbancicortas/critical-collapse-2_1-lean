module

public import CriticalCollapse.Proofs.RrChainB.FInitialWeights
public import CriticalCollapse.Proofs.RrChainB.FCompactProfile
public import CriticalCollapse.Proofs.RrChainB.DC2SourceMetric
public import CriticalCollapse.Proofs.Prio7.SourceOutgoingChart

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData RiEps Ri211 GammaCe Elem Rrx294

/-- RR-63-F, I-m: the actual epsilon cone's entire Bondi radius
interval lies in the enlarged background image. Its displacement
is uniform in epsilon on the source range. -/
theorem rr63F_sourceInitialRadiusCoverage {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let b := -(curveCoeffEps c L 0/4*|uIn|^(c^2+2))
      let bE := vCurveEps c L eps uIn
      let r := fun v => S.radius (uIn,v)
      let rE := fun v => S.radiusEps (uIn,v)
      uIn < bE ∧ bE < b ∧
      rE '' Icc uIn bE ⊆ r '' Icc uIn b ∧
      ∀ v ∈ Icc uIn bE, |rE v-r v| ≤ C*eps := by
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨K,hK,HK⟩ := rr63F_initialConeWeights hn hL
  let U := min UC (min UM (min UO 1))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let e := min eC (min eM (min (1/16:ℝ) (min eP (K/(8*C)))))
  refine ⟨C,hC,U,lt_min hUC (lt_min hUM (lt_min hUO.1 one_pos)),
    e,lt_min heC (lt_min heM (lt_min (by norm_num)
      (lt_min (by dsimp [eP]; positivity) (by positivity)))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE b bE r rE
  obtain ⟨hUC',hUM',hUO',hU1⟩ : U ≤ UC ∧ U ≤ UM ∧ U ≤ UO ∧ U ≤ 1 := by simp [U,min_le_iff]
  obtain ⟨heC',heM',he16',heP',heK'⟩ :
      e ≤ eC ∧ e ≤ eM ∧ e ≤ 1/16 ∧ e ≤ eP ∧ e ≤ K/(8*C) := by simp [e,min_le_iff]
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have ha1 := liftU hU1
  have hUabs : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [ha1.1]
  have he16 := (liftE he16').2.le.trans (min_le_left _ _)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hEO := HO c hc uIn (liftU hUO') eps (liftE he16')
  have ha : uIn < bE := hEO.2.1 uIn ⟨le_rfl,hEO.1.le⟩
  have hEneg : bE < 0 := vCurveEps_neg c L eps _ hL hce hu.2
  have hGap : |bE|/2 ≤ b-bE := rr63F_initialCurveMargin hL hc0 hc1 ha1 ⟨he.1,he16⟩
    ((liftE heP').2.le.trans (min_le_left _ _))
  have hb : bE < b := by
    have H : 0 < |bE|/2 := by positivity [abs_pos.mpr hEneg.ne]
    linarith only [hGap,H]
  have hSegB : ∀ v ∈ Icc uIn b, (uIn,v) ∈ S.domain := by
    intro v hv
    rw [hdomB]
    exact ⟨le_rfl,hu.2,hv.1,hv.2⟩
  have hSegE : ∀ v ∈ Icc uIn bE, (uIn,v) ∈ S.domainEps := by
    intro v hv
    rw [hdomE]
    exact ⟨le_rfl,hEO.1.le,hv.1,hv.2⟩
  have hrB : ContDiffOn ℝ 1 S.radius S.domain := S.solution.2.2.2.1.of_le (by norm_num)
  have hrE : ContDiffOn ℝ 1 S.radiusEps S.domainEps := S.solutionEps.2.2.2.1.of_le (by norm_num)
  have hCfamily := HC c hc uIn (liftU hUC') eps (liftE heC') S hdomB hdomE hdB hdE
  have hMfamily := HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE
  have hLowerB (v : ℝ) (hv : v ∈ Icc uIn b) : 1/2 ≤ partialV S.domain S.radius (uIn,v) := by
    have hKB : 0 < curveCoeffEps c L 0/4 :=
      div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
    have H := Prio7.rr63B_backgroundOutgoingLower hKB hL.le
      (hdomB ▸ S.solution) (hdomB ▸ hdB) (uIn,v) (hdomB ▸ hSegB v hv)
    rw [hdomB]
    exact H
  have hmB := (rr63F_sourceRadialImage hrB hSegB (fun v hv =>
    (by norm_num : (0:ℝ) < 1/2).trans_le (hLowerB v hv))).1
  have hmE := (rr63F_sourceRadialImage hrE hSegE (fun v hv =>
    (by norm_num : (0:ℝ) < 1/4).trans_le (hMfamily _ (hSegE v hv)).2.2.1.1)).1
  have hAbs (v : ℝ) (hv : v ∈ Icc uIn bE) : |rE v-r v| ≤ C*eps*|uIn|^3 := by
    have hp := hSegE v hv
    have hs := (hMfamily (uIn,v) hp).2.2.2.2.2.2.2.2.2.2
    have hr0 := (hdB.1 (uIn,v) (hSegB v ⟨hv.1,hv.2.trans hb.le⟩)).1
    have hD := (hCfamily (uIn,v) hp).2.2.2.2
    change |rE v-r v| ≤ C*eps*(r v)^2*|uIn| at hD
    calc
      _ ≤ C*eps*(r v)^2*|uIn| := hD
      _ ≤ C*eps*|uIn|^2*|uIn| := by
        have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hs 2) (mul_nonneg hC.le he.1.le)
        exact mul_le_mul_of_nonneg_right H (abs_nonneg _)
      _ = _ := by ring
  have hWeight := HK c hc uIn ha1 eps ⟨he.1,he16⟩ bE ⟨ha.le,le_rfl⟩
  have hCutCoeff : C*eps ≤ K/8 := by
    have H := (liftE heK').2.le.trans (min_le_left _ _)
    have H' := (le_div_iff₀ (show 0 < 8*C by positivity)).1 H
    linarith only [H']
  have hShift : |rE bE-r bE| ≤ (b-bE)/4 := by
    calc
      _ ≤ C*eps*|uIn|^3 := hAbs bE ⟨ha.le,le_rfl⟩
      _ ≤ (K/8)*|uIn|^3 := mul_le_mul_of_nonneg_right hCutCoeff (by positivity)
      _ = (K*|uIn|^3)/8 := by ring
      _ ≤ |bE|/8 := div_le_div_of_nonneg_right hWeight.2.1 (by norm_num)
      _ ≤ _ := by linarith only [hGap]
  have hZero : r uIn = rE uIn :=
    ((hdB.1 _ (hSegB _ ⟨le_rfl,ha.le.trans hb.le⟩)).2.mpr rfl).trans
      (((hdE.1 _ (hSegE _ ⟨le_rfl,ha.le⟩)).2.mpr rfl).symm)
  have hcover := rr63F_initialRadiusCoverage ha.le hb.le
    (hrB.continuousOn.comp (by fun_prop) hSegB) (hrE.continuousOn.comp (by fun_prop) hSegE)
    hmB.monotoneOn hmE.monotoneOn hZero
    (fun v hv => ⟨partialV S.domain S.radius (uIn,v),
      (by norm_num : (1/4:ℝ) ≤ 1/2).trans (hLowerB v ⟨hv.1.le,hv.2.le⟩),
      rr63Dc2I2_verticalDerivative (hrB.differentiableOn (by norm_num) _ (hSegB _ ⟨hv.1.le,hv.2.le⟩)) hSegB⟩)
    hShift
  refine ⟨ha,hb,hcover,?_⟩
  intro v hv
  apply (hAbs v hv).trans
  exact mul_le_of_le_one_right (by positivity [he.1]) (pow_le_one₀ (abs_nonneg _) hUabs)

end CriticalCollapse.RrChainB
