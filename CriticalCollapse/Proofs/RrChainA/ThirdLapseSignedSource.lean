module

public import CriticalCollapse.Proofs.RrChainA.ThirdLapseForcingSource
public import CriticalCollapse.Proofs.RrChainA.ThirdLapseActualTransport
public import CriticalCollapse.Proofs.RrChainA.HigherLapseBoundary
public import CriticalCollapse.Proofs.RrChainA.HigherLapseIntegral
public import CriticalCollapse.Proofs.RrChainA.CleanLapseBelowSeam
public import CriticalCollapse.Proofs.Ria279.C3LapseB24SourceFive

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4 K6d and RR-F1-L1, the signed and unsigned third lapse
bounds on the prescribed closed Region I development. The actual
third seam term is transported with its sign and needs no size estimate. -/
theorem rrF1L1_thirdSigned_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      let L := logLapseError D.OmegaEpsSq ce
      let h₂ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      let h₃ := derivWithin h₂ (Icc a (epsilonSeam c Λ eps))
      ∀ p ∈ G,
        let W := |p.1|^(ce^2+1)*|p.2|^(-ce^2-2)
        let J := partialV G (partialV G (partialV G L)) p
        |J-(if a < p.2 then h₃ p.2 else 0)| ≤ B*W ∧
        |J| ≤ B*W+(if a < p.2 then |h₃ p.2| else 0) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hecap,HA⟩ := r63b4_thirdLapseForcing_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,he16,HB⟩ := rrF1L1_higherBoundaryConverted hn hΛ
  obtain ⟨C,hC,UC,hUC,eC,heC,_,HC⟩ := rrF1L1_cleanBelowSeam_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UA (min UB (min UC UG))
  let e := min eA (min eB eC)
  let K := A+B+C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,U,by dsimp [U]; have := hUG.1; positivity,e,by dsimp [e]; positivity,
    (min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUC',hUG'⟩ := hU
  have he' : eps < eA ∧ eps < eB ∧ eps < eC := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heB',heC'⟩ := he'
  have he16' := heB'.trans_le he16
  have ha := uEps_neg he
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hClose := (HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16' ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩).2.2
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 he.le he16'.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hForce⟩ := HA c hc uIn hu hUA' eps he heA' hi
  change D.domainEps = G at hDG
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro L h₂ h₃ p hp W J
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hSigned : |J-(if a < p.2 then h₃ p.2 else 0)| ≤ K*W := by
    by_cases hAbove : a < p.2
    · simp only [hAbove,ite_true]
      obtain ⟨_,hSeg⟩ := rrP_outgoingTransportSegment hΛ hce ha hp hAbove.le
      let Q := partialV G (partialV G (partialU G (partialV G L)))
      have hReg := ribC3lapse_waveSourceRegularity (c := ce) (LocRi191.gtContU_solution_two hs)
        hG0 hs.2.2.2.2.1
      have hQ := (contDiffOn_partialV (n := 0)
        (contDiffOn_partialV (n := 1) hReg hs.2.1) hs.2.1).continuousOn
      have hInt : IntervalIntegrable (fun t => Q (t,p.2)) volume p.1 a := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hp.2.1]
        exact hQ.comp (continuous_id.prodMk continuous_const).continuousOn hSeg
      have hBound := rrF1L1_higherForcingClippedIntegral (k := 2)
        hp.2.1 hAbove.le (hG0 hp).2 (sq_nonneg ce) hA.le hInt (by
          intro t ht
          have htG := hSeg t ht
          have htU := abs_pos.mpr ((hG0 htG).1.trans_lt (hG0 htG).2).ne
          have htV := abs_pos.mpr (hG0 htG).2.ne
          have hh := hForce (t,p.2) htG
          have hweight : (|t|/|p.2|)^(ce^2)/|p.2|^2 =
              |t|^(ce^2)*|p.2|^(-ce^2-2) := ribC3lapse_weight htU htV
          rw [mul_div_assoc,hweight] at hh
          exact hh)
      have hEq := rrF1L1_actualThirdTransport hn hΛ hc he he16'.le D hDB hDG hClose p hp hAbove
      change J-h₃ p.2 = _ at hEq
      rw [hEq]
      have hBnd := (HB c eps uIn hc he heB'.le hu hUB' D hDB hDBc p hp hAbove).2
      exact ((abs_sub _ _).trans (add_le_add hBnd hBound)).trans
        (by change B*W+A*W ≤ K*W; dsimp only [K]; nlinarith [mul_nonneg hC.le hW])
    · simp only [hAbove,ite_false,sub_zero]
      have hClean := (HC c hc uIn hu hUC' eps he heC' hi
        D.OmegaEpsSq D.radiusEps D.phiEps hs hdD p hp (le_of_not_gt hAbove)).2.2.2.2.2
      rw [mul_assoc] at hClean
      exact hClean.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hW)
  refine ⟨hSigned,?_⟩
  let H := if a < p.2 then h₃ p.2 else 0
  have hAbs : |H| = if a < p.2 then |h₃ p.2| else 0 := by
    by_cases hAbove : a < p.2 <;> simp [H,hAbove]
  rw [← hAbs]
  have hh := abs_add_le (J-H) H
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add hSigned le_rfl)

end CriticalCollapse.RrChainA
