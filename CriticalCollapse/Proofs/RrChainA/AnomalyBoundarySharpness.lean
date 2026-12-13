module

public import CriticalCollapse.Proofs.RrChainA.AnomalyOnCone
public import CriticalCollapse.Proofs.RrChainA.AnomalySharpness

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology GammaCe Rrx294 Ri211 Riabc272 Ria279 Rij276 GarfExact DoubleNull NCData Elem

/-- Graph nodes R63B-1/RR-F1-L1 (RR-63B-STEPS L77–89;
RR-F1-DOWNSTREAM L50–58): the first actual tangential lapse jet has the
signed anomaly identity. Only finite source solution regularity is used;
there is no smoothness or boundary-jet premise. -/
theorem rrF1L1_firstBoundaryJet {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (c : ℝ)
    {v : ℝ} (hv : v ∈ Icc a b) :
    derivWithin (fun w => Real.log (D.OmegaEpsSq (a,w))-
      Real.log (garfinkleGamma ((1-eps)*c) (a,w)/2)) (Icc a b) v =
    (1-eps)^2*derivWithin (fun w => Real.log (D.OmegaSq (a,w))-
      Real.log (garfinkleGamma c (a,w)/2)) (Icc a b) v +
    eps*(2-eps)*(partialV D.domain (partialV D.domain D.radius) (a,v)/
      partialV D.domain D.radius (a,v)) := by
  have hpath : ContDiffOn ℝ 1 (fun w : ℝ => (a,w)) (Icc a b) := by fun_prop
  have hbg : DifferentiableOn ℝ (fun w => Real.log (D.OmegaSq (a,w))-
      Real.log (garfinkleGamma c (a,w)/2)) (Icc a b) :=
    (((D.solution.2.2.1.of_le (by norm_num)).comp hpath D.cone).log
      (fun w hw => (D.solution.2.2.2.2.2.1 _ (D.cone w hw)).ne')).differentiableOn (by norm_num)
      |>.sub ((r63b1_garfinkleLogTrace hb c).differentiableOn (by simp))
  have hd := ((hbg v hv).hasDerivWithinAt.const_mul ((1-eps)^2)).add (rrF1H_firstDerivative D hv)
  have heq : EqOn (fun w => Real.log (D.OmegaEpsSq (a,w))-
      Real.log (garfinkleGamma ((1-eps)*c) (a,w)/2))
      (fun w => (1-eps)^2*(Real.log (D.OmegaSq (a,w))-
        Real.log (garfinkleGamma c (a,w)/2)) +
        eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,w))) (Icc a b) :=
    fun w hw => (r63b1_boundaryValues D hb c w hw).2.2.2
  exact (hd.congr_of_mem heq hv).derivWithin (uniqueDiffOn_Icc D.hab v hv)

/-- Graph node RR-F1-L1, sharpness ( C1):
the actual source lapse's first boundary jet has a quantitative lower bound
with the growing square-root ratio. The background improved lapse bound
and positive H-low are derived from the equations and centre data. The
source-data carrier is explicit; no derivative majorant is assumed. -/
theorem rrF1L1_firstBoundaryLower {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ b > 0, ∃ U > 0, U ≤ 1 ∧ ∀ c uIn a z eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      0 < eps → eps ≤ 1 → ∀ D : NonCollapsingSolutionData a z eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi → z < 0 →
      ∀ v ∈ Icc a z, |v| ≤ |a|/4 →
      (b*eps*|Λ| *(|a|/|v|)^(1/2 : ℝ)-B)*
        (|a| *(|a|/|v|)^(c^2+1/2)) ≤
      |derivWithin (fun w => Real.log (D.OmegaEpsSq (a,w))-
        Real.log (garfinkleGamma ((1-eps)*c) (a,w)/2)) (Icc a z) v| := by
  obtain ⟨b,hb,UL,hUL,hUL1,HL⟩ := rrF1H_lowerBound hn hΛ
  obtain ⟨C0,_hC0,B,hB,UB,hUB,_hUB1,HB⟩ := rr63aU_estimates7 hn hΛ
  refine ⟨B,hB,b,hb,min UL UB,lt_min hUL hUB,(min_le_left _ _).trans hUL1,?_⟩
  intro c uIn a z eps hc huIn hcut he0 he1 D hdom hdata hz v hv hquarter
  have hs : IsDoubleNullSolution 2 Λ D.domain D.OmegaSq D.radius D.phi :=
    ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.2.2⟩
  have hs' := hs
  have hd' := hdata
  rw [hdom] at hs' hd'
  have hp := D.cone v hv
  have hp' := hp
  rw [hdom] at hp'
  have hpar : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/16)
  have H := HB c (curveCoeffEps c Λ 0) uIn hpar huIn (hcut.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hs' hd'
  have hrad := (H.2.2.1.1 (a,v) hp').1
  have hrU : D.radius (a,v) ≤ |a| := by
    rw [abs_of_neg hp'.2.1]
    linarith only [hrad.2.2.2.2.2.1,hv.1,hv.2,hz]
  have ha0 : 0 < |a| := abs_pos.mpr hp'.2.1.ne
  have hv0 : 0 < |v| := abs_pos.mpr (hv.2.trans_lt hz).ne
  have hX : 0 < |a|/|v| := div_pos ha0 hv0
  have hbg := (H.2.2.1.2.2.2 (a,v) hp').2.2.1
  have hOlog : ContDiffOn ℝ 1 (fun p => Real.log (D.OmegaSq p)) D.domain :=
    (D.solution.2.2.1.of_le (by norm_num)).log
      (fun p hq => (D.solution.2.2.2.2.2.1 p hq).ne')
  have hGlog : ContDiffOn ℝ 1 (logLapse c) D.domain :=
    (((GarfExact.garfExact_lapse_smooth c).1.mono
      (by rw [hdom]; exact regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))).of_le (by simp))
  have hL : ContDiffOn ℝ 1 (logLapseError D.OmegaSq c) D.domain := by
    have he : (fun p => Real.log (lapse c p)) = logLapse c := by
      funext p
      simp only [lapse,Real.log_exp]
    exact hOlog.sub (he.symm ▸ hGlog)
  have htrace := trace_hasDerivWithinAt D.cone (hL.differentiableOn (by norm_num) (a,v) hp)
  have heq : EqOn (fun w => Real.log (D.OmegaSq (a,w))-
      Real.log (garfinkleGamma c (a,w)/2)) (fun w => logLapseError D.OmegaSq c (a,w)) (Icc a z) := by
    intro w hw
    have hq : (a,w) ∈ garfinkleDomain := ⟨hw.1,hw.2.trans_lt hz⟩
    change Real.log (D.OmegaSq (a,w))-Real.log (garfinkleGamma c (a,w)/2) =
      logLapseError D.OmegaSq c (a,w)
    rw [LocexRi184.garfinkleGamma_eq c hq]
    simp [logLapseError,GarfExact.gamma,GarfExact.lapse]
  have hident := (htrace.congr_of_mem heq hv).derivWithin (uniqueDiffOn_Icc D.hab v hv)
  rw [← hdom] at hbg
  have hbg' : |derivWithin (fun w => Real.log (D.OmegaSq (a,w))-
      Real.log (garfinkleGamma c (a,w)/2)) (Icc a z) v| ≤
      B*(|a| *(|a|/|v|)^(c^2+1/2)) := by
    rw [hident]
    have hw : |a|^(c^2+1/2)*|v|^(-c^2-1/2) = (|a|/|v|)^(c^2+1/2) := by
      rw [show -c^2-1/2 = -(c^2+1/2) by ring,
        Real.div_rpow ha0.le hv0.le,Real.rpow_neg hv0.le]
      ring
    rw [hw] at hbg
    have hm := mul_le_mul_of_nonneg_left hrU (mul_nonneg hB.le (Real.rpow_nonneg hX.le (c^2+1/2)))
    exact hbg.trans (by nlinarith only [hm])
  have hlo := (HL c uIn eps hc huIn (hcut.trans (min_le_left _ _)) he0 he1
    D.OmegaSq D.radius D.phi hs' hd' (a,v) hp' hquarter).2
  rw [← hdom] at hlo
  have hw : |a|^(c^2+2)*|v|^(-c^2-1) =
      (|a|/|v|)^(1/2 : ℝ)*(|a| *(|a|/|v|)^(c^2+1/2)) := by
    have hU : |a| *|a|^(c^2+1) = |a|^(c^2+2) := by
      calc
        _ = |a|^(1 : ℝ)*|a|^(c^2+1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ha0]; congr 1; ring
    have hratio : (|a|/|v|)^(c^2+1) = |a|^(c^2+1)*|v|^(-c^2-1) := by
      rw [show -c^2-1 = -(c^2+1) by ring,
        Real.div_rpow ha0.le hv0.le,Real.rpow_neg hv0.le]
      ring
    calc
      _ = |a| *(|a|/|v|)^(c^2+1) := by rw [hratio,← mul_assoc,hU]
      _ = |a| *((|a|/|v|)^(1/2 : ℝ)*(|a|/|v|)^(c^2+1/2)) := by
        rw [← Real.rpow_add hX]; congr 2; ring
      _ = _ := by ring
  dsimp only [Prod.fst,Prod.snd] at hlo
  have hweight := congrArg (fun t : ℝ => b*eps*|Λ| *t) hw
  have hid := rrF1L1_firstBoundaryJet D hz c hv
  have hcoeff : 0 ≤ (1-eps)^2 := sq_nonneg _
  have hcoeff1 : (1-eps)^2 ≤ 1 := by nlinarith only [he0,he1]
  have hbgscaled := mul_le_mul hcoeff1 hbg' (abs_nonneg _) (by positivity : 0 ≤ (1 : ℝ))
  rw [one_mul] at hbgscaled
  have hanom := abs_sub_le
    (derivWithin (fun w => Real.log (D.OmegaEpsSq (a,w))-
      Real.log (garfinkleGamma ((1-eps)*c) (a,w)/2)) (Icc a z) v) 0
    ((1-eps)^2*derivWithin (fun w => Real.log (D.OmegaSq (a,w))-
      Real.log (garfinkleGamma c (a,w)/2)) (Icc a z) v)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hcoeff] at hanom
  rw [hid] at hanom
  simp only [add_sub_cancel_left] at hanom
  rw [← hid] at hanom
  have hsigned := le_abs_self (eps*(2-eps)*
    (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v)))
  nlinarith only [hlo,hweight,hsigned,hanom,hbgscaled]

/-- Graph node RR-F1-L1, sharpness ( C1):
for any proposed uniform coefficient the actual first lapse trace exceeds
that coefficient at the source curve endpoint, for all sufficiently small
epsilon. Even the larger background weight with radius replaced by
abs(u_epsilon) fails. One background cutoff is selected before the proposed
coefficient, cone, epsilon and source-data carrier. This is the full
sharpness implication on prescribed solution/data carriers, not an
existence statement for those carriers. -/
theorem rrF1L1_noUniformFirstBoundaryJet {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ M : ℝ,
      ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      M*(|uEps eps| *(|uEps eps|/|epsilonSeam c Λ eps|)^(c^2+1/2)) <
      |derivWithin (fun w => Real.log (D.OmegaEpsSq (uEps eps,w))-
        Real.log (garfinkleGamma ((1-eps)*c) (uEps eps,w)/2))
          (Icc (uEps eps) (epsilonSeam c Λ eps)) (epsilonSeam c Λ eps)| := by
  obtain ⟨B,hB,b,hb,U,hU,hU1,HL⟩ := rrF1L1_firstBoundaryLower hn hΛ
  refine ⟨U,hU,hU1,?_⟩
  intro M
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hbΛ : 0 < b*|Λ| := mul_pos hb hΛabs
  filter_upwards [rrF1L1_endpointRatioUnbounded hn hΛ ((B+M+1)/(b*|Λ|)),
    rrF1L1_endpointRatioUnbounded hn hΛ 2,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/16))]
    with eps hratio hratio2 heps heps1
  intro c uIn hc huIn hcut D hdom hdata
  have he0 : 0 < eps := heps
  have he1 : eps ≤ 1/16 := le_of_lt heps1
  have heOne : eps ≤ 1 := he1.trans (by norm_num)
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hsh := rrP_parameterShifts hc0 hc1 he0.le he1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hsh.2.2.2.1])
  have ha : uEps eps < 0 := uEps_neg he0
  have hz : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps (uEps eps) hΛ hce ha
  have hT : 0 < |uEps eps| := abs_pos.mpr ha.ne
  have hW : 0 < |epsilonSeam c Λ eps| := abs_pos.mpr hz.ne
  have hX : 0 < |uEps eps|/|epsilonSeam c Λ eps| := div_pos hT hW
  have hR := hratio2 c hc
  have hR1 := mul_le_of_le_one_left
    (Real.rpow_nonneg hX.le (1/2 : ℝ)) heOne
  have hroot : 2 < Real.sqrt (|uEps eps|/|epsilonSeam c Λ eps|) := by
    rw [Real.sqrt_eq_rpow]
    exact hR.trans_le hR1
  have hsquare := Real.sq_sqrt hX.le
  have hX4 : 4 < |uEps eps|/|epsilonSeam c Λ eps| := by nlinarith only [hsquare,hroot]
  have hquarter : |epsilonSeam c Λ eps| ≤ |uEps eps|/4 := by
    have hh := (lt_div_iff₀ hW).mp hX4
    linarith only [hh]
  have hl := HL c uIn (uEps eps) (epsilonSeam c Λ eps) eps hc huIn hcut
    he0 heOne D hdom hdata hz (epsilonSeam c Λ eps) ⟨D.hab.le,le_rfl⟩ hquarter
  have hg := (div_lt_iff₀ hbΛ).mp (hratio c hc)
  have hcoef : M < b*eps*|Λ| *(|uEps eps|/|epsilonSeam c Λ eps|)^(1/2 : ℝ)-B := by
    nlinarith only [hg]
  have hp : 0 < |uEps eps| *(|uEps eps|/|epsilonSeam c Λ eps|)^(c^2+1/2) :=
    mul_pos hT (Real.rpow_pos_of_pos hX _)
  exact (mul_lt_mul_of_pos_right hcoef hp).trans_le hl

/-- Graph node RR-F1-L1, sharpness ( C1):
the unrenormalized first lapse jet fails the literal c_epsilon improved
radius-weight estimate on the prescribed source cone, with its actual
perturbed radius. The bound fails for every proposed uniform coefficient;
the background cutoff is fixed before that coefficient and before the cone.
All radius and parameter comparisons are derived, not imposed. -/
theorem rrF1L1_noUniformImprovedFirstJet {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ M : ℝ, 0 < M →
      ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn < 0 → |uIn| ≤ U →
      ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      M*D.radiusEps (uEps eps,epsilonSeam c Λ eps)*
        |uEps eps|^((cEps c eps)^2+1/2)*|epsilonSeam c Λ eps|^(-(cEps c eps)^2-1/2) <
      |derivWithin (fun w => Real.log (D.OmegaEpsSq (uEps eps,w))-
        Real.log (garfinkleGamma ((1-eps)*c) (uEps eps,w)/2))
          (Icc (uEps eps) (epsilonSeam c Λ eps)) (epsilonSeam c Λ eps)| := by
  obtain ⟨US,hUS,hUS1,HS⟩ := rrF1L1_noUniformFirstBoundaryJet hn hΛ
  obtain ⟨C0,_hC0,B,_hB,UB,hUB,_hUB1,HB⟩ := rr63aU_estimates7 hn hΛ
  refine ⟨min US UB,lt_min hUS hUB,(min_le_left _ _).trans hUS1,?_⟩
  intro M hM
  filter_upwards [HS M,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/16))]
    with eps hfail heps heps1
  intro c uIn hc huIn hcut D hdom hdata
  have he0 : 0 < eps := heps
  have he1 : eps ≤ 1/16 := le_of_lt heps1
  have hf := hfail c uIn hc huIn (hcut.trans (min_le_left _ _)) D hdom hdata
  have hs : IsDoubleNullSolution 2 Λ D.domain D.OmegaSq D.radius D.phi :=
    ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
      D.solution.2.2.2.2.2⟩
  have hs' := hs
  have hd' := hdata
  rw [hdom] at hs' hd'
  have hp := D.cone (epsilonSeam c Λ eps) ⟨D.hab.le,le_rfl⟩
  rw [hdom] at hp
  have hpar : (c^2,curveCoeffEps c Λ 0) ∈ campaignParameters n Λ := by
    simpa only [cEps,sub_zero,one_mul] using
      r63b3srcClipped_epsParameters8 hn hΛ hc (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1/16)
  have H := HB c (curveCoeffEps c Λ 0) uIn hpar huIn (hcut.trans (min_le_right _ _))
    D.OmegaSq D.radius D.phi hs' hd'
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hsh := rrP_parameterShifts hc0 hc1 he0.le he1
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hsh.2.2.2.1])
  have ha : uEps eps < 0 := uEps_neg he0
  have hz : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps (uEps eps) hΛ hce ha
  have hT : 0 < |uEps eps| := abs_pos.mpr ha.ne
  have hW : 0 < |epsilonSeam c Λ eps| := abs_pos.mpr hz.ne
  have hTW : |epsilonSeam c Λ eps| ≤ |uEps eps| := by
    rw [abs_of_neg hz,abs_of_neg ha]
    linarith only [D.hab]
  have hX : 1 ≤ |uEps eps|/|epsilonSeam c Λ eps| := (one_le_div hW).2 hTW
  have hrad := (H.2.2.1.1 (uEps eps,epsilonSeam c Λ eps) hp).1
  have hrU : D.radiusEps (uEps eps,epsilonSeam c Λ eps) ≤ |uEps eps| := by
    rw [D.radius_data (epsilonSeam c Λ eps) ⟨D.hab.le,le_rfl⟩,abs_of_neg ha]
    linarith only [hrad.2.2.2.2.2.1,D.hab,hz]
  have hpow := Real.rpow_le_rpow_of_exponent_le hX
    (show (cEps c eps)^2+1/2 ≤ c^2+1/2 by linarith only [hsh.2.2.2.2.1])
  have hw : |uEps eps|^((cEps c eps)^2+1/2)*|epsilonSeam c Λ eps|^(-(cEps c eps)^2-1/2) =
      (|uEps eps|/|epsilonSeam c Λ eps|)^((cEps c eps)^2+1/2) := by
    rw [show -(cEps c eps)^2-1/2 = -((cEps c eps)^2+1/2) by ring,
      Real.div_rpow hT.le hW.le,Real.rpow_neg hW.le]
    ring
  have hweight := mul_le_mul hrU hpow
    (Real.rpow_nonneg (by positivity : 0 ≤ |uEps eps|/|epsilonSeam c Λ eps|) _) hT.le
  have hm := mul_le_mul_of_nonneg_left hweight hM.le
  have hm' : M*D.radiusEps (uEps eps,epsilonSeam c Λ eps)*
      |uEps eps|^((cEps c eps)^2+1/2)*|epsilonSeam c Λ eps|^(-(cEps c eps)^2-1/2) ≤
      M*(|uEps eps| *(|uEps eps|/|epsilonSeam c Λ eps|)^(c^2+1/2)) := by
    rw [mul_assoc (M*D.radiusEps _),hw]
    simpa only [mul_assoc] using hm
  exact hm'.trans_lt hf

end CriticalCollapse.RrChainA
