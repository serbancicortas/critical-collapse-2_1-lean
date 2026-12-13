module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapNormalization
public import CriticalCollapse.Proofs.RrChainB.FromFullC
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, bootstrap initialization):
the two degenerate normalizations are continuous up to the centre on
the actual source triangle. The compact Taylor constants are qualitative
and impose no uniform bound or new threshold depending on the fields. -/
theorem rr63C_sourceBootstrapNormalization {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0, ∃ eB > 0, ∀ c uIn eps : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min eB (eps1 uIn)) →
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let df := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      let g := fun q => S.OmegaSq q/partialV D S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let dl := logarithmicGammaDifference g ge eps
      ∀ p ∈ D, ∀ a beta γ M N : ℝ, 0 ≤ a → 0 < M → 0 < N →
        ContinuousOn (fun q => deltaEnergy D df (uEps eps) q /
          (M*eps^2*S.radius q*|q.1|^beta)) (deltaTriangle (uEps eps) p) ∧
        ContinuousOn (fun q => |partialV D dr q| /
          (N*eps*(S.radius q)^2*|q.1/q.2|^a)) (deltaTriangle (uEps eps) p) ∧
        ContinuousOn (fun q => |dl q|/(eps*|q.1|^γ)) (deltaTriangle (uEps eps) p) ∧
        ∀ q ∈ deltaTriangle (uEps eps) p, dl (q.1,q.1) = 0 := by
  obtain ⟨UJ,hUJ,eJ,heJ,HJ⟩ := rr63Dc2J_actualRegion hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let U := min UJ UO
  let eB := min eJ (min (1/16 : ℝ) (1/(16*(1+|Real.log (|L|)/Real.log 4|))))
  have hU1 : U ≤ 1 := (min_le_right _ _).trans (hUO.2.trans (by norm_num))
  have heB16 : eB ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  have heBP : eB ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U,lt_min hUJ hUO.1,eB,lt_min heJ (lt_min (by norm_num) (by positivity)),?_⟩
  intro c uIn eps hc hu he S hdomB hdomE hdB hdE D df dr g ge dl p hp a beta γ M N ha hM hN
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have he16 : eps ≤ 1/16 := ((he.2.trans_le (min_le_left _ _)).le).trans heB16
  have heP := ((he.2.trans_le (min_le_left _ _)).le).trans heBP
  have huJ : uIn ∈ Ico (-UJ) 0 := ⟨by linarith only [hu.1,min_le_left UJ UO],hu.2⟩
  have huO : uIn ∈ Ico (-UO) 0 := ⟨by linarith only [hu.1,min_le_right UJ UO],hu.2⟩
  have heJ' : eps ∈ Ioo 0 (min eJ (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  have horder := HO c hc uIn huO eps
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le heB16)
      (he.2.trans_le (min_le_right _ _))⟩
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hcommon : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 heP
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hpu := hpR.2.1.trans_lt (uEps_neg he.1)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  have hsub : deltaTriangle (uEps eps) p ⊆ D := by
    change deltaTriangle (uEps eps) p ⊆ S.domainEps
    rw [hdomE]
    exact rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hpR
  let T := deltaTriangle (uEps eps) p
  have hqv (q : ℝ × ℝ) (hq : q ∈ T) : q.2 < 0 := hq.2.2.2.trans_lt hpv
  have hqu (q : ℝ × ℝ) (hq : q ∈ T) : q.1 < 0 := hq.2.2.1.trans_lt (hqv q hq)
  have hwidth (q : ℝ × ℝ) (hq : q ∈ T) : 0 ≤ q.2-q.1 ∧ q.2-q.1 ≤ 1 :=
    ⟨sub_nonneg.mpr hq.2.2.1,by linarith only [hqv q hq,hq.1,hpR.1,hu1]⟩
  have hsB := S.solution
  have hdB' := hdB
  have hsE := S.solutionEps
  have hdE' := hdE
  rw [hdomB] at hsB hdB'
  rw [hdomE] at hsE hdE'
  have hJ := HJ c uIn eps hc huJ heJ' S.OmegaSq S.radius S.phi
    S.OmegaEpsSq S.radiusEps S.phiEps hsB hdB' hsE hdE'
  rw [← hdomE] at hJ
  have hs2 : IsDoubleNullSolution 2 L
      (regionK (c^2) (curveCoeffEps c L 0/4) uIn) S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,hsB.2.1,hsB.2.2.1.of_le (by norm_num),hsB.2.2.2.1.of_le (by norm_num),
      hsB.2.2.2.2.1.of_le (by norm_num),hsB.2.2.2.2.2⟩
  have hKc : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have Hrad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps) hKc hL.le hs2 hdB'
  have hr (q : ℝ × ℝ) (hq : q ∈ T) : (q.2-q.1)/4 ≤ S.radius q := by
    have H := (Hrad q (hdomB ▸ hcommon (hsub hq))).2.1
    linarith only [H]
  have hD := S.solutionEps.2.1
  have hdr : ContDiffOn ℝ 4 dr D :=
    S.solutionEps.2.2.2.1.sub (S.solution.2.2.2.1.mono hcommon)
  have hbSol := Model2.isDoubleNullSolution_mono S.solution hcommon hD
  have hBc := LocRi191.hasCenterData_restrict
    (GtMisc.gt19_solution_two S.solution) hdB hcommon hD
  have hcenter (s : ℝ) (hs : s ∈ Icc uIn (uEps eps)) : (s,s) ∈ D := by
    change (s,s) ∈ S.domainEps
    rw [hdomE]
    exact ⟨hs.1,hs.2,le_rfl,(horder.2.1 s hs).le⟩
  have hz := rr63Dc2I2_radiusDifferenceBoundary S hcommon hdB hdE horder.1 hcenter
  have hbase (q : ℝ × ℝ) (hq : q ∈ T) : partialV D dr (min q.2 (uEps eps),q.2) = 0 := by
    by_cases h : q.2 ≤ uEps eps
    · rw [min_eq_left h]
      exact (hz.1 q.2 ⟨hpR.1.trans (hq.1.trans hq.2.2.1),h⟩).2
    · have hh := (not_le.mp h).le
      rw [min_eq_right hh]
      have hq' : (uEps eps,q.2) ∈ regionIEps uIn (uEps eps) c L eps :=
        hdomE ▸ hsub ⟨hpR.2.1,le_rfl,hh,hq.2.2.2⟩
      exact hz.2 q.2 ⟨hh,hq'.2.2.2⟩
  obtain ⟨Kr,hKr,HKr⟩ := rr63C_radiusBootstrapInitialVanishing hD hdr hsub
    (fun s hs => by
      have hsD := hsub hs
      have hb := hBc.2 (s,s) hsD rfl
      have hec := hdE.2 (s,s) hsD rfl
      exact rr63C_radiusBootstrapCentre hbSol S.solutionEps hsD
        ((hBc.1 (s,s) hsD).2.mpr rfl) ((hdE.1 (s,s) hsD).2.mpr rfl)
        hb.2.2.2.2.1 hec.2.2.2.2.1 hb.1 hec.1) hbase
  obtain ⟨Ke,hKe,HKe⟩ := rr63Dc2I2_compactEnergy hD hJ.1 hsub (fun s hs => by
    obtain ⟨_,_,_,_,_,_,_,_,hj⟩ := hJ.2 s ⟨hpR.1.trans hs.1,hs.2.1⟩
    have heq := partialU_partialV_comm (hJ.1.of_le (by norm_num)) hD (hsub hs) (by
      rw [hdomE]
      exact horder.2.2 (hdomE ▸ hsub hs))
    exact ⟨by simpa using hj 0 1 (by norm_num),by simpa using hj 1 0 (by norm_num),
      by simpa using hj 0 2 (by norm_num),
      heq.symm.trans (by simpa using hj 1 1 (by norm_num))⟩)
  have hrC : ContinuousOn S.radius T := S.solution.2.2.2.1.continuousOn.mono (hsub.trans hcommon)
  have hUC : ContinuousOn (fun q : ℝ × ℝ => |q.1|^beta) T :=
    continuous_fst.abs.continuousOn.rpow_const
      (fun q hq => Or.inl (abs_pos.mpr (hqu q hq).ne).ne')
  have hXC : ContinuousOn (fun q : ℝ × ℝ => |q.1/q.2|^a) T :=
    ((continuous_fst.continuousOn.div continuous_snd.continuousOn
      (fun q hq => (hqv q hq).ne)).abs).rpow_const
        (fun q hq => Or.inl (abs_pos.mpr (div_ne_zero (hqu q hq).ne (hqv q hq).ne)).ne')
  obtain ⟨q₀,hq₀,hmin⟩ := (rr63Dc2I2_triangleCompact (uEps eps) p).exists_isMinOn
    ⟨p,le_rfl,hpR.2.1,hpR.2.2.1,le_rfl⟩ hUC
  let m := |q₀.1|^beta
  have hm : 0 < m := Real.rpow_pos_of_pos (abs_pos.mpr (hqu q₀ hq₀).ne) _
  have heps := he.1
  refine ⟨?_,?_,?_,?_⟩
  · apply rr63C_normalizedOfPowerBound (j := 1) (K := Ke^2/10) (C := M*eps^2*m/4)
      (by positivity) (by positivity) (rr63C_truncatedEnergyContinuous hD (hJ.1.of_le (by norm_num)) hsub)
      ((hrC.const_mul (M*eps^2)).mul hUC)
    · intro q hq
      have h := mul_le_mul (hr q hq) (hmin hq) hm.le
        (show 0 ≤ S.radius q from (hdB.1 q (hcommon (hsub hq))).1)
      have H := mul_le_mul_of_nonneg_left h (show 0 ≤ M*eps^2 by positivity)
      change (M*eps^2*m/4)*(q.2-q.1)^1 ≤ M*eps^2*S.radius q*|q.1|^beta
      convert H using 1 <;> ring
    · intro q hq
      have A : 0 ≤ deltaEnergy D df (uEps eps) q := add_nonneg
        (intervalIntegral.integral_nonneg hq.2.2.1 (fun _ _ => sq_nonneg _))
        (intervalIntegral.integral_nonneg (le_min hq.2.2.1 hq.2.1) (fun _ _ => sq_nonneg _))
      rw [abs_of_nonneg A]
      refine (HKe q hq).trans ?_
      have HH := pow_le_pow_of_le_one (hwidth q hq).1 (hwidth q hq).2 (by decide : 2 ≤ 5)
      exact mul_le_mul_of_nonneg_left HH (by positivity)
  · apply rr63C_normalizedOfPowerBound (j := 2) (K := Kr) (C := N*eps/16)
      (by positivity) hKr (((contDiffOn_partialV (n := 3) hdr hD).continuousOn.abs).mono hsub)
      (((hrC.pow 2).const_mul (N*eps)).mul hXC) ?_ (by simpa only [abs_abs] using HKr)
    intro q hq
    have hX : 1 ≤ |q.1/q.2| := by
      rw [abs_div,le_div_iff₀ (abs_pos.mpr (hqv q hq).ne),one_mul,
        abs_of_neg (hqv q hq),abs_of_neg (hqu q hq)]
      exact neg_le_neg hq.2.2.1
    have H₁ := pow_le_pow_left₀ (div_nonneg (hwidth q hq).1 (by norm_num)) (hr q hq) 2
    have H₂ := Real.one_le_rpow hX ha
    have H := mul_le_mul_of_nonneg_left (mul_le_mul H₁ H₂ (by norm_num) (sq_nonneg (S.radius q)))
      (show 0 ≤ N*eps by positivity)
    change (N*eps/16)*(q.2-q.1)^2 ≤ N*eps*(S.radius q)^2*|q.1/q.2|^a
    convert H using 1 <;> ring

  · have hrv := rrF1D_backgroundOutgoing hKc hL.le hsB hdB'
    rw [← hdomB] at hrv
    have hDg (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D S.radius q := by
      rw [Model2.partialV_subset hcommon hD hq
        (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hcommon hq))]
      exact hrv q (hcommon hq)
    have hgC : ContDiffOn ℝ 3 g D := (S.solution.2.2.1.mono hcommon).div
      (contDiffOn_partialV (S.solution.2.2.2.1.mono hcommon) hD)
      (fun q hq => (hDg q hq).ne')
    have hglog := hgC.log (fun q hq => (div_pos
      (S.solution.2.2.2.2.2.1 q (hcommon hq)) (hDg q hq)).ne')
    obtain ⟨hge,hge0⟩ := rr63E_actualGammaRegularity hL.le hce (uEps_neg he.1) S hdomE rfl hdE
    have hgelog := hge.log (fun q hq => (hge0 q hq).ne')
    have hdl : ContDiffOn ℝ 3 dl D :=
      hgelog.sub (contDiffOn_const.add (contDiffOn_const.mul hglog))
    have hW : ContinuousOn (fun q : ℝ × ℝ => |q.1|^γ) T :=
      continuous_fst.abs.continuousOn.rpow_const
        (fun q hq => Or.inl (abs_pos.mpr (hqu q hq).ne).ne')
    exact (hdl.continuousOn.abs.mono hsub).div (hW.const_mul eps) (fun q hq =>
      (mul_pos he.1 (Real.rpow_pos_of_pos (abs_pos.mpr (hqu q hq).ne) _)).ne')
  · intro q hq
    have hC := hcenter q.1 ⟨hpR.1.trans hq.1,hq.2.1⟩
    have hb := hBc.2 (q.1,q.1) hC rfl
    have hec := hdE.2 (q.1,q.1) hC rfl
    have hg2 : g (q.1,q.1) = 2 := by dsimp only [g]; rw [hb.1,hb.2.2.2.2.1]; norm_num
    have hge2 : ge (q.1,q.1) = 2 := by dsimp only [ge]; rw [hec.1,hec.2.2.2.2.1]; norm_num
    dsimp only [dl,logarithmicGammaDifference]
    rw [hg2,hge2]
    ring

end CriticalCollapse.RrChainB
