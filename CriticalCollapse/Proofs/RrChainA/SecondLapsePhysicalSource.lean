module

public import CriticalCollapse.Proofs.RrChainA.SecondLapsePhysicalWeights
public import CriticalCollapse.Proofs.RrChainA.SecondLapseSignedSource
public import CriticalCollapse.Proofs.RrChainA.ImprovedLapseConeSource
public import CriticalCollapse.Proofs.RrChainA.ConeRadiusJetCongr

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4 K5e, the corrected second physical lapse bound on the
prescribed development. The two carriers agree on their cone jets,
so the retained anomalies in K4 and K5 use the same background trace. -/
theorem r63b4_secondLapsePhysical_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
      let h₀ := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let h₁ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h₂ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      ∀ p ∈ G,
        let X := |p.1|/|p.2|
        |partialV G (partialV G D.OmegaEpsSq) p-partialV G (partialV G (lapse ce)) p| ≤
          B*X^(2*ce^2+3/2)+B*X^(ce^2)*
            (if a < p.2 then |h₂ p.2|+|h₁ p.2|/|p.2|+|h₀ p.2|/|p.2|^2 else 0) := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hecap,HA⟩ := rrF1L1_secondSigned_source hn hΛ
  obtain ⟨J,hJ,B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_improvedLapseCone_source hn hΛ
  obtain ⟨C,hC,UC,hUC,eC,heC,_,HC⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let U := min UA (min UB (min UC (min UR UG)))
  let e := min eA (min eB (min eC eR))
  let K := 2*(B*(4*J))+B*(A+|Λ|/2+(C+1)*J)
  let M := K+B+B*(C+1)+2*(16*B)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 < M := by dsimp [M]; have := zero_lt_one.trans_le hB; positivity
  refine ⟨M,hM,U,by dsimp [U]; have := hUG.1; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hUC',hUR',hUG'⟩ := hU
  have he' : eps < eA ∧ eps < eB ∧ eps < eC ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heB',heC',heR'⟩ := he'
  have ha := uEps_neg he
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hCap16 : 1/(200*(n:ℝ)^2) ≤ 1/16 := by
    apply (div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
    nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]
  have he16 := (heA'.trans_le hecap).trans_le hCap16
  have hu1 : -1 < uIn := by rw [abs_of_neg hu] at hUG'; linarith only [hUG',hUG.2]
  have hTop := (HG c hc uIn ⟨by rw [abs_of_neg hu] at hUG'; linarith only [hUG'],hu⟩ eps
    ⟨he,lt_min he16 ((bn01_between_iff hu hu1 he).1 ⟨hi,ha⟩)⟩).2.1 a ⟨hi.le,le_rfl⟩
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 he.le he16.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hcAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hShift.2.2.2.2.1.trans hc1.le
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  obtain ⟨DA,_,hDGA,_,hdA,hConeA,hSecond⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hOmega,hImproved⟩ := HB c hc uIn hu hUB' eps he heB' hi
  obtain ⟨DC,_,hDGC,_,hdC,hConeC,hCrude⟩ := HC c hc uIn hu hUC' eps he heC' hi
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hSol (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G) : IsDoubleNullSolution 3 Λ G E.OmegaEpsSq E.radiusEps E.phiEps := by
    rw [← hE]
    exact E.solutionEps
  have hUniq (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G) (hD : HasCenterData G (phiCenterLog ce) E.OmegaEpsSq E.radiusEps E.phiEps)
      (hC : ∀ v, (a,v) ∈ G →
        E.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        E.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le hTop (hSol E hE) hs hD hd
      (fun v hv => (hC v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
      (fun v hv => (hC v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hEq := hUniq D hDG hdD hConeD
  have hEqA := hUniq DA hDGA hdA hConeA
  have hEqC := hUniq DC hDGC hdC hConeC
  have hJet := r63b4_backgroundConeRadiusJets_congr DA D
    (fun v hv => (hConeA v (hEdge v hv)).1.trans (hConeD v (hEdge v hv)).1.symm)
  have hLog : EqOn (logLapseError DA.OmegaEpsSq ce) (logLapseError D.OmegaEpsSq ce) G :=
    fun p hp => congrArg (fun x => Real.log x-Real.log (lapse ce p))
      ((hEqA p hp).1.trans (hEq p hp).1.symm)
  have hLC : EqOn (fun q => Real.log (DC.OmegaEpsSq q)) (fun q => Real.log (D.OmegaEpsSq q)) G :=
    fun p hp => congrArg Real.log ((hEqC p hp).1.trans (hEq p hp).1.symm)
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro h₀ h₁ h₂ p hp X
  let H₀ := if a < p.2 then h₀ p.2 else 0
  let H₁ := if a < p.2 then h₁ p.2 else 0
  let H₂ := if a < p.2 then h₂ p.2 else 0
  let hb₂ := fun v => eps*(2-eps)*
    (partialV DA.domain (partialV DA.domain (partialV DA.domain DA.radius)) (a,v)/
      partialV DA.domain DA.radius (a,v)-
      (partialV DA.domain (partialV DA.domain DA.radius) (a,v)/
        partialV DA.domain DA.radius (a,v))^2)
  have hMem := hG0 hp
  have hR : D.radiusEps p ≤ |p.1| := by
    rw [(hEq p hp).2.1,abs_of_neg (hMem.1.trans_lt hMem.2)]
    linarith only [(hRows p hp).2.2.2.2.2.2.1,hMem.1.trans_lt hMem.2,hMem.2]
  have hL₁ := (hCrude p hp).2.2.2.1
  rw [partialV_congr hLC hp] at hL₁
  have h₂eq : (if a < p.2 then hb₂ p.2 else 0) = H₂ := by
    by_cases hAbove : a < p.2
    · have hv := (rrP_outgoingTransportSegment hΛ hce ha hp hAbove.le).1
      obtain ⟨hJ₁,hJ₂,hJ₃⟩ := hJet p.2 hv
      simp only [H₂,hAbove,ite_true]
      dsimp only [h₂,hb₂]
      rw [hJ₁,hJ₂,hJ₃]
    · simp only [H₂,hAbove,ite_false]
  have hL₂ := (hSecond p hp).1
  change |partialV G (partialV G (logLapseError DA.OmegaEpsSq ce)) p+Λ/2-
    (if a < p.2 then hb₂ p.2 else 0)| ≤ _ at hL₂
  rw [h₂eq,partialV_congr (fun q hq => partialV_congr hLog hq) hp] at hL₂
  have hh := r63b4_secondLapsePhysicalWeights (LocRi191.gtContU_solution_two (hSol D hDG))
    hG0 hcAbs (show 0 ≤ B*(4*J) by positivity) hJ.le hA.le
    (show 0 ≤ 16*B by positivity) hC.le hp hR (hOmega p hp) hL₁
    (hImproved p hp).2.2 (hImproved p hp).1 hL₂
  change _ ≤ K*X^(2*ce^2+3/2)+
    X^(ce^2)*(B*|H₂|+B*(C+1)*|H₁|/|p.2|+2*(16*B)*|H₀|/|p.2|^2) at hh
  refine hh.trans ?_
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hM₁ : B ≤ M := by dsimp [M]; linarith [mul_nonneg hB₀ (show 0 ≤ C+1 by positivity)]
  have hM₂ : B*(C+1) ≤ M := by dsimp [M]; linarith
  have hM₃ : 2*(16*B) ≤ M := by dsimp [M]; linarith [mul_nonneg hB₀ (show 0 ≤ C+1 by positivity)]
  have hClean : K ≤ M := by
    dsimp [M]
    linarith [mul_nonneg hB₀ (show 0 ≤ C+1 by positivity)]
  apply add_le_add (mul_le_mul_of_nonneg_right hClean (Real.rpow_nonneg hX _))
  by_cases hAbove : a < p.2
  · simp only [H₀,H₁,H₂,hAbove,ite_true]
    calc
      _ = X^(ce^2)*(B*|h₂ p.2|+(B*(C+1))*(|h₁ p.2|/|p.2|)+
          (2*(16*B))*(|h₀ p.2|/|p.2|^2)) := by ring
      _ ≤ X^(ce^2)*(M*|h₂ p.2|+M*(|h₁ p.2|/|p.2|)+M*(|h₀ p.2|/|p.2|^2)) := by gcongr
      _ = _ := by ring
  · simp [H₀,H₁,H₂,hAbove]

end CriticalCollapse.RrChainA
