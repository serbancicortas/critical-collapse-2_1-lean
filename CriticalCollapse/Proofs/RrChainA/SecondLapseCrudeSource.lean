module

public import CriticalCollapse.Proofs.RrChainA.SecondLapseSignedSource
public import CriticalCollapse.Proofs.RrChainA.SecondLapseAnomalyAbsorption
public import CriticalCollapse.Proofs.RrChainA.SecondLapseCrude

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4 K5f on the prescribed Region I development. The second
lapse error uses the signed K5d bound and the actual H2 estimate.
The first lapse and the bootstrap lapse are compared on that same region. -/
theorem r63b4_secondLapseCrude_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
      ∀ p ∈ G,
        |partialV G (partialV G (fun q => Real.log (D.OmegaEpsSq q))) p| ≤ B/|p.2|^2 ∧
        |partialV G (partialV G D.OmegaEpsSq) p| ≤ B*(|p.1|/|p.2|)^(ce^2)/|p.2|^2 := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hecap,HA⟩ := rrF1L1_secondSigned_source hn hΛ
  obtain ⟨B,hB,UB,hUB,HB⟩ := rrF1L1_secondAnomalyCrude hn hΛ
  obtain ⟨C,hC,UC,hUC,eC,heC,_,HC⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨R,hR,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UA (min UB (min UC (min UR UG)))
  let e := min eA (min eC eR)
  let T := A+B+|Λ|/2+1
  let J := T+R*(T+C^2)
  have hT : 0 < T := by dsimp [T]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨J,hJ,U,by dsimp [U]; have := hUG.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUC',hUR',hUG'⟩ := hU
  have he' : eps < eA ∧ eps < eC ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heC',heR'⟩ := he'
  have ha := uEps_neg he
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps < 1/16 :=
    (heA'.trans_le hecap).trans_le ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hTop := (HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16 ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩).2.1 a ⟨hi.le,le_rfl⟩
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 he.le he16.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hCeBound : ce^2 ≤ 1 := hShift.2.2.2.2.1.trans hc1.le
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  obtain ⟨D,hDB,hDG,hDBc,hd,hCone,hSigned⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨D',_,hDG',_,hd',hCone',hFirst⟩ := HC c hc uIn hu hUC' eps he heC' hi
  obtain ⟨Ω,r,φ,hs,hdR,hConeR,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  change D.domainEps = G at hDG
  change D'.domainEps = G at hDG'
  have hsD : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have hsD' : IsDoubleNullSolution 3 Λ G D'.OmegaEpsSq D'.radiusEps D'.phiEps := by
    rw [← hDG']
    exact D'.solutionEps
  have hEdge (v : ℝ) (hv : v ∈ Icc a (vCurveEps c Λ eps a)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hDerivative v (hv : v ∈ Icc a (vCurveEps c Λ eps a)) :
      0 < partialV G r (a,v) :=
    (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1)
  have hEq := r63b4_prescribedRegionI_eq hΛ ha hi.le hTop hsD hs hd hdR
    (fun v hv => (hCone v (hEdge v hv)).1.trans (hConeR v (hEdge v hv)).1.symm)
    (fun v hv => (hCone v (hEdge v hv)).2.trans (hConeR v (hEdge v hv)).2.symm) hDerivative
  have hEq' := r63b4_prescribedRegionI_eq hΛ ha hi.le hTop hsD' hs hd' hdR
    (fun v hv => (hCone' v (hEdge v hv)).1.trans (hConeR v (hEdge v hv)).1.symm)
    (fun v hv => (hCone' v (hEdge v hv)).2.trans (hConeR v (hEdge v hv)).2.symm) hDerivative
  have hLog : EqOn (fun q => Real.log (D'.OmegaEpsSq q))
      (fun q => Real.log (D.OmegaEpsSq q)) G :=
    fun q hq => congrArg Real.log ((hEq' q hq).1.trans (hEq q hq).1.symm)
  refine ⟨D,hDB,hDG,hDBc,hd,hCone,?_⟩
  intro p hp
  have hAbsU : |p.1| ≤ |uIn| := by
    rw [abs_of_neg ((hG0 hp).1.trans_lt (hG0 hp).2),abs_of_neg hu]
    exact neg_le_neg hp.1
  have hUnit : |p.1| ≤ 1 := (hAbsU.trans hUG').trans (hUG.2.trans (by norm_num))
  have hFirstLog := (hFirst p hp).2.2.2.1
  rw [partialV_congr hLog hp] at hFirstLog
  have hSecond := (hSigned p hp).2
  have hAnomaly := HB c eps uIn hc he he16.le hu hUB' D hDB hDBc p hp
  have hSecond' := hSecond.trans (add_le_add le_rfl (hAnomaly.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hB.le (he16.le.trans (by norm_num)))
      (sq_nonneg _))))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hOmega,_⟩ := hRows p hp
  rw [← (hEq p hp).1] at hOmega
  have hh := r63b4_crudeSecondOutgoingLapse (c := ce) (A := R) (B := A) (H := B)
    (LocRi191.gtContU_solution_two hsD) hG0 hCeBound hA.le hp hUnit hOmega hFirstLog hSecond'
  refine ⟨hh.1.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)),?_⟩
  · change T ≤ J
    dsimp only [J]
    have := mul_nonneg hR.le (add_nonneg hT.le (sq_nonneg C))
    linarith
  · refine hh.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (sq_nonneg _))
    change R*(T+C^2) ≤ J
    dsimp only [J]
    linarith only [hT]

end CriticalCollapse.RrChainA
