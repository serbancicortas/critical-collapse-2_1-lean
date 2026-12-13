module

public import CriticalCollapse.Proofs.RrChainA.HigherLapseBoundary
public import CriticalCollapse.Proofs.RrChainA.CleanLapseBelowSeam
public import CriticalCollapse.Proofs.RrChainA.HigherLapseIntegral
public import CriticalCollapse.Proofs.RrChainA.SecondLapseActualTransport
public import CriticalCollapse.Proofs.RrChainA.ThirdLapseActualTransport
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.Prio7
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 RiEps Ria279 Rij276 Rrx294 GammaCe RrChainA

/-- RR-F1-L1 orders two and three, and R63B-4 K5d/K6d above the
seam. The T2-L2 and T2-L3 traces and exact transport yield both signed
bounds from the two bulk derivative estimates on the same solution. -/
theorem rrF1L1_higherSignedAboveSeam {n : ℕ} {Λ A : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hA : 0 ≤ A) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∀ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      let L := logLapseError D.OmegaEpsSq ce
      let h2 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      let h3 := derivWithin h2 (Icc a (epsilonSeam c Λ eps))
      (∀ p ∈ G,
        |partialU G (partialV G (partialV G L)) p| ≤ A*(|p.1|^(ce^2)*|p.2|^(-ce^2-1)) ∧
        |partialV G (partialV G (partialU G (partialV G L))) p| ≤
          A*(|p.1|^(ce^2)*|p.2|^(-ce^2-2))) →
      ∀ p ∈ G, a < p.2 →
        |partialV G (partialV G L) p+Λ/2-h2 p.2| ≤ C*(|p.1|/|p.2|)^(ce^2+1) ∧
        |partialV G (partialV G (partialV G L)) p-h3 p.2| ≤
          C*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) := by
  obtain ⟨B,hB,UB,hUB,e,he,he16,HB⟩ := rrF1L1_higherBoundaryConverted hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let C := B+A+|Λ|/2
  refine ⟨C,by dsimp [C]; positivity,min UB UG,lt_min hUB hUG.1,e,he,he16,?_⟩
  intro c hc uIn hu eps heps a G ce D hDB hDE hd L h2 h3 hRows p hp ha
  have he' := heps.2.trans_le (min_le_left e (eps1 uIn))
  have he16' := (he'.trans_le he16).le
  have huB : |uIn| ≤ UB := by
    have hh := (neg_le_neg (min_le_left UB UG)).trans hu.1
    rw [abs_of_neg hu.2]
    linarith only [hh]
  have huG : uIn ∈ Ico (-UG) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_right UB UG)).trans hu.1,hu.2⟩
  have hClose := (HG c hc uIn huG eps ⟨heps.1,
    lt_min (he'.trans_le he16) (heps.2.trans_le (min_le_right _ _))⟩).2.2
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.1.le he16'
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hD0 : G ⊆ D0 :=
    (r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hce (uEps_neg heps.1)).trans
      (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have hp0 := hD0 hp
  have hUpos := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hVpos := abs_pos.mpr hp0.2.ne
  let X := |p.1|/|p.2|
  have hX : 1 ≤ X := by
    apply (le_div_iff₀ hVpos).2
    rw [one_mul,abs_of_neg hp0.2,abs_of_neg (hp0.1.trans_lt hp0.2)]
    exact neg_le_neg hp0.1
  have hua : p.1 ≤ a := hp.2.1
  have hSeg := (rrP_outgoingTransportSegment hΛ hce (uEps_neg heps.1) hp ha.le).2
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDE]
    exact D.solutionEps
  have hg := Model2.isDoubleNullSolution_mono (garfExact_solution ce 3 (by norm_num)) hD0 hs.2.1
  have hLog : ContDiffOn ℝ 3 L G :=
    (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
      (hg.2.2.1.log (fun q hq => (hg.2.2.2.2.2.1 q hq).ne'))
  let F₂ := partialU G (partialV G (partialV G L))
  let F₃ := partialV G (partialV G (partialU G (partialV G L)))
  have hCont₂ : ContinuousOn F₂ G :=
    (contDiffOn_partialU (n := 0)
      (contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hLog hs.2.1) hs.2.1)
      hs.2.1).continuousOn
  have hWave := ribC3lapse_waveSourceRegularity (c := ce)
    (LocRi191.gtContU_solution_two hs) hD0 hs.2.2.2.2.1
  have hCont₃ : ContinuousOn F₃ G :=
    (contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1) hWave hs.2.1)
      hs.2.1).continuousOn
  have hInt₂ : IntervalIntegrable (fun t => F₂ (t,p.2)) volume p.1 a :=
    (hCont₂.comp (by fun_prop) hSeg).intervalIntegrable_of_Icc hua
  have hInt₃ : IntervalIntegrable (fun t => F₃ (t,p.2)) volume p.1 a :=
    (hCont₃.comp (by fun_prop) hSeg).intervalIntegrable_of_Icc hua
  have hI₂ := rrF1L1_higherForcingClippedIntegral hua ha.le hp0.2 (sq_nonneg ce)
    hA hInt₂ (fun t ht => (hRows _ (hSeg t ht)).1)
  have hI₃ := rrF1L1_higherForcingClippedIntegral hua ha.le hp0.2 (sq_nonneg ce)
    hA hInt₃ (fun t ht => (hRows _ (hSeg t ht)).2)
  have hPow₂ : |p.1|^(ce^2+1)*|p.2|^(-ce^2-1) = X^(ce^2+1) := by
    dsimp only [X]
    rw [Real.div_rpow hUpos.le hVpos.le,div_eq_mul_inv,← Real.rpow_neg hVpos.le]
    congr 2
    ring
  rw [hPow₂] at hI₂
  obtain ⟨hB₂,hB₃⟩ := HB c eps uIn hc heps.1 he'.le hu.2 huB D hDB hd p hp ha
  have hT₂ := rrF1L1_actualSecondTransport hn hΛ hc heps.1 he16' D hDB hDE hClose p hp ha
  have hT₃ := rrF1L1_actualThirdTransport hn hΛ hc heps.1 he16' D hDB hDE hClose p hp ha
  have hJet₂ (t : ℝ) (ht : t ∈ Icc p.1 a) :=
    rrF1L1_secondJetForcing hs hg (hSeg t ht) (hClose (hSeg t ht))
  have hT₂' :
      partialV G (partialV G L) p+Λ/2-h2 p.2 =
        (1-eps)^2*(partialV D.domain (partialV D.domain (logLapseError D.OmegaSq c)) (a,p.2)+Λ/2)+
          eps*(2-eps)*Λ/2-∫ t in p.1..a, F₂ (t,p.2) := by
    refine hT₂.trans ?_
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hua]
    intro t ht
    exact (hJet₂ t ht).symm
  have hShiftBound : |eps*(2-eps)*Λ/2| ≤ (|Λ|/2)*X^(ce^2+1) := by
    have he2 : 0 ≤ eps*(2-eps) := by
      exact mul_nonneg heps.1.le (by linarith only [he16'])
    have heMax : eps*(2-eps) ≤ 1 := by nlinarith only [sq_nonneg (1-eps)]
    rw [abs_div,abs_mul,abs_of_nonneg he2,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ |Λ|/2 := div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg Λ) heMax) (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow hX (by positivity))
  constructor
  · rw [hT₂']
    calc
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ B*X^(ce^2+1)+(|Λ|/2)*X^(ce^2+1)+A*X^(ce^2+1) :=
        add_le_add (add_le_add hB₂ hShiftBound) hI₂
      _ = _ := by dsimp only [C]; ring
  · rw [hT₃]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ (B+A)*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) :=
        (add_le_add hB₃ hI₃).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- RR-F1-L1 orders two and three (RR-F1-DOWNSTREAM §2.1).
The exact signed anomalies occur only on the above-seam branch. The
clean estimates on the complementary closed branch transfer by
RR-63-A, with common cutoffs for the two branches. -/
theorem rrF1L1_higherSignedOnRegion {n : ℕ} {Λ A : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hA : 0 ≤ A) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∀ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
      let L := logLapseError D.OmegaEpsSq ce
      let h2 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      let h3 := derivWithin h2 (Icc a (epsilonSeam c Λ eps))
      (∀ p ∈ G,
        |partialU G (partialV G (partialV G L)) p| ≤ A*(|p.1|^(ce^2)*|p.2|^(-ce^2-1)) ∧
        |partialV G (partialV G (partialU G (partialV G L))) p| ≤
          A*(|p.1|^(ce^2)*|p.2|^(-ce^2-2))) →
      ∀ p ∈ G,
        |partialV G (partialV G L) p+Λ/2-(if a < p.2 then h2 p.2 else 0)| ≤ C*(|p.1|/|p.2|)^(ce^2+1) ∧
        |partialV G (partialV G (partialV G L)) p-(if a < p.2 then h3 p.2 else 0)| ≤
          C*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) := by
  obtain ⟨B,hB,UB,hUB,eB,heB,heCap,HB⟩ := rrF1L1_higherSignedAboveSeam hn hΛ hA
  obtain ⟨C,hC,UC,hUC,eC,heC,_,HC⟩ := rrF1L1_cleanBelowSeam_source hn hΛ
  let U := min (min UB UC) (1/2)
  let e := min eB eC
  let K := max B C
  refine ⟨K,hB.trans_le (le_max_left _ _),U,lt_min (lt_min hUB hUC) (by norm_num),
    e,lt_min heB heC,(min_le_left _ _).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce D hDB hDE hdB hdE L h2 h3 hRows p hp
  have heps1 := he.2.trans_le (min_le_right e (eps1 uIn))
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  by_cases ha : a < p.2
  · rw [ite_eq_left ha,ite_eq_left ha]
    have huB : uIn ∈ Ico (-UB) (0:ℝ) :=
      ⟨(neg_le_neg (show U ≤ UB from (min_le_left _ _).trans (min_le_left _ _))).trans hu.1,
        hu.2⟩
    have heB' : eps ∈ Ioo (0:ℝ) (min eB (eps1 uIn)) :=
      ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left eB eC))) heps1⟩
    obtain ⟨hb₂,hb₃⟩ := HB c hc uIn huB eps heB' D hDB hDE hdB hRows p hp ha
    exact ⟨hb₂.trans (mul_le_mul_of_nonneg_right (le_max_left B C) (by positivity)),
      hb₃.trans (mul_le_mul_of_nonneg_right (le_max_left B C) (by positivity))⟩
  · rw [ite_eq_right ha,ite_eq_right ha,sub_zero,sub_zero]
    have hu1 : -1 < uIn := by
      have hh := huAbs.trans (min_le_right _ _)
      rw [abs_of_neg hu.2] at hh
      linarith only [hh]
    have hIn := ((bn01_between_iff hu.2 hu1 he.1).2 heps1).1
    have hUC' := huAbs.trans ((min_le_left _ _).trans (min_le_right UB UC))
    have heC' := he.2.trans_le ((min_le_left _ _).trans (min_le_right eB eC))
    have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
      rw [← hDE]
      exact D.solutionEps
    obtain ⟨_,_,_,_,hc₂,hc₃⟩ :=
      HC c hc uIn hu.2 hUC' eps he.1 heC' hIn
        D.OmegaEpsSq D.radiusEps D.phiEps hs hdE p hp (le_of_not_gt ha)
    have hc₃' : |partialV G (partialV G (partialV G L)) p| ≤
        C*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) := by
      simpa only [mul_assoc] using hc₃
    exact ⟨hc₂.trans (mul_le_mul_of_nonneg_right (le_max_right B C) (by positivity)),
      hc₃'.trans (mul_le_mul_of_nonneg_right (le_max_right B C) (by positivity))⟩

end CriticalCollapse.Prio7
