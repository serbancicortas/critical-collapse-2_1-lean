module

public import CriticalCollapse.Proofs.RrChainA.SecondLapseForcingSource
public import CriticalCollapse.Proofs.RrChainA.SecondLapseActualTransport
public import CriticalCollapse.Proofs.RrChainA.CleanLapseBelowSeam
public import CriticalCollapse.Proofs.RrChainA.HigherLapseBoundary
public import CriticalCollapse.Proofs.RrChainA.HigherLapseIntegral

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4 K5d and RR-F1-L1 at order two. The closed Region I estimate
subtracts the actual signed seam anomaly, retaining the shift by Λ/2.
The same development also satisfies the unsigned version. -/
theorem rrF1L1_secondSigned_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
      let h2 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      ∀ p ∈ G,
        let X := |p.1|/|p.2|
        let J := partialV G (partialV G L) p+Λ/2
        |J-(if a < p.2 then h2 p.2 else 0)| ≤ B*X^(ce^2+1) ∧
        |J| ≤ B*X^(ce^2+1)+(if a < p.2 then |h2 p.2| else 0) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hecap,HA⟩ := r63b4_secondLapseForcing_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := rrF1L1_higherBoundaryConverted hn hΛ
  obtain ⟨C,hC,UC,hUC,eC,heC,_,HC⟩ := rrF1L1_cleanBelowSeam_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UA (min UB (min UC UG))
  let e := min eA (min eB eC)
  let K := A+B+C+|Λ|/2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,U,by dsimp [U]; have := hUG.1; positivity,e,by dsimp [e]; positivity,
    (min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUC',hUG'⟩ := hU
  have he' : eps < eA ∧ eps < eB ∧ eps < eC := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heB',heC'⟩ := he'
  have ha := uEps_neg he
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps < 1/16 :=
    (heA'.trans_le hecap).trans_le ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hClose := (HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16 ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩).2.2
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 he.le he16.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  obtain ⟨D,hDB,hDG,hDBc,hd,hcone,hForce⟩ := HA c hc uIn hu hUA' eps he heA' hi
  change D.domainEps = G at hDG
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have hRef := Model2.isDoubleNullSolution_mono
    (garfExact_solution ce 3 (by norm_num)) hG0 hs.2.1
  refine ⟨D,hDB,hDG,hDBc,hd,hcone,?_⟩
  intro L h2 p hp X J
  have hneg := hG0 hp
  have hUpos := abs_pos.mpr (hneg.1.trans_lt hneg.2).ne
  have hVpos := abs_pos.mpr hneg.2.ne
  have hX : 1 ≤ X := by
    apply (le_div_iff₀ hVpos).2
    rw [one_mul,abs_of_neg hneg.2,abs_of_neg (hneg.1.trans_lt hneg.2)]
    exact neg_le_neg hneg.1
  have hXpow : 1 ≤ X^(ce^2+1) := Real.one_le_rpow hX (by positivity)
  have hSigned : |J-(if a < p.2 then h2 p.2 else 0)| ≤ K*X^(ce^2+1) := by
    by_cases habove : a < p.2
    · simp only [habove,ite_true]
      obtain ⟨_,hSeg⟩ := rrP_outgoingTransportSegment hΛ hce ha hp habove.le
      have hIdentity := rrF1L1_actualSecondTransport hn hΛ hc he he16.le D hDB hDG hClose p hp habove
      let jet := partialV G (partialV G L)
      have hL : ContDiffOn ℝ 3 L G := by
        exact (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
          (hRef.2.2.1.log (fun q hq => (hRef.2.2.2.2.2.1 q hq).ne'))
      have hJet : ContDiffOn ℝ 1 jet G :=
        contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hL hs.2.1) hs.2.1
      have hInt : IntervalIntegrable (fun t => partialU G jet (t,p.2)) volume p.1 a := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hp.2.1]
        exact (contDiffOn_partialU (n := 0) hJet hs.2.1).continuousOn.comp
          (continuous_id.prodMk continuous_const).continuousOn hSeg
      have hIntegral := rrF1L1_higherForcingClippedIntegral (k := 1)
        hp.2.1 habove.le hneg.2 (sq_nonneg ce) hA.le hInt (by
          intro t ht
          rw [show -ce^2-(1:ℝ) = -(ce^2)-1 by ring]
          simpa only [mul_assoc] using hForce (t,p.2) (hSeg t ht))
      have hWeight : |p.1|^(ce^2+1)*|p.2|^(-ce^2-1) = X^(ce^2+1) := by
        dsimp only [X]
        rw [Real.div_rpow hUpos.le hVpos.le,div_eq_mul_inv,← Real.rpow_neg hVpos.le,
          show -(ce^2+1) = -ce^2-1 by ring]
      have hEq := intervalIntegral.integral_congr (μ := volume) (a := p.1) (b := a)
        (f := fun t => partialU G jet (t,p.2)) (g := fun t =>
        -(partialV G (partialU G D.phiEps) (t,p.2)*partialV G D.phiEps (t,p.2)+
          partialU G D.phiEps (t,p.2)*partialV G (partialV G D.phiEps) (t,p.2)-
          (partialV G (partialU G (phi ce)) (t,p.2)*partialV G (phi ce) (t,p.2)+
          partialU G (phi ce) (t,p.2)*partialV G (partialV G (phi ce)) (t,p.2)))+
          (Λ/2)*partialV G D.OmegaEpsSq (t,p.2)) (by
            intro t ht
            have ht' := hSeg t (by simpa only [uIcc_of_le hp.2.1] using ht)
            exact rrF1L1_secondJetForcing hs hRef ht' (hClose ht'))
      rw [← hEq] at hIdentity
      rw [hWeight] at hIntegral
      have hCone := (HB c eps uIn hc he heB'.le hu hUB' D hDB hDBc p hp habove).1
      have hSmall : 0 ≤ eps*(2-eps) ∧ eps*(2-eps) ≤ 1 :=
        ⟨mul_nonneg he.le (by linarith only [he16]),by nlinarith only [sq_nonneg (1-eps)]⟩
      have hShiftBound : |eps*(2-eps)*Λ/2| ≤ (|Λ|/2)*X^(ce^2+1) := by
        rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_mul,
          abs_of_nonneg hSmall.1]
        exact ((div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg Λ) hSmall.2)
          (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hXpow))
      rw [show J-h2 p.2 = _ from hIdentity]
      refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      refine (add_le_add (add_le_add hCone hShiftBound) hIntegral).trans ?_
      dsimp only [K]
      nlinarith only [mul_nonneg hC.le (show 0 ≤ X^(ce^2+1) by positivity)]
    · simp only [habove,ite_false,sub_zero]
      exact ((HC c hc uIn hu hUC' eps he heC' hi D.OmegaEpsSq D.radiusEps D.phiEps
        hs hd p hp (le_of_not_gt habove)).2.2.2.2.1).trans
          (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [hA, hB, abs_nonneg Λ]) (by positivity))
  refine ⟨hSigned,?_⟩
  have hh := (abs_add_le (J-(if a < p.2 then h2 p.2 else 0))
    (if a < p.2 then h2 p.2 else 0)).trans (add_le_add hSigned le_rfl)
  simpa only [sub_add_cancel,apply_ite (fun x : ℝ => |x|),abs_zero] using hh

end CriticalCollapse.RrChainA
