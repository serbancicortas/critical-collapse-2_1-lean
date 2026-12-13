module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseFullSource
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusRegion
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusBoundary
public import CriticalCollapse.Proofs.RrChainA.IncomingLapsePhysical
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rij276 Rrx294 MiscBGB GammaCe RiEps

/-- R63B-4 K3a–K3c (RR-63B-STEPS L211–213) on the same prescribed
development as the first-lapse estimates. Compact-past uniqueness
identifies its radius and lapse with the bootstrap fields. -/
theorem r63b4_firstRadius_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
        let r := D.radiusEps
        let X := |p.1|/|p.2|
        |partialU G (partialV G (partialV G r)) p| ≤ B*X^(ce^2+1) ∧
        |partialV G (partialU G (partialU G r)) p| ≤ B*X^(ce^2) ∧
        |partialV G (partialV G r) p| ≤ B*r p*X^(ce^2+1) ∧
        |partialU G (partialU G r) p| ≤ B*|p.1| := by
  obtain ⟨A,hA,U0,hU0,e0,he0,hecap,H0⟩ := r63b3_source hn hΛ
  obtain ⟨T,hT,UL,hUL,eL,heL,_,HL⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨E,hE,UE,hUE,eE,heE,he16,HE⟩ := r63b4_outgoingRadiusSecondBoundary hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  let uSmall := 1/(2*(1+A))
  let U := min uSmall (min UG (min U0 (min UL UE)))
  let e := min e0 (min eL eE)
  let N := 2*(n : ℝ)
  let P := (|Λ|/2)*(T+A)
  let Q := (|Λ|/2)*(A*(1+T)+A)
  let B := 1+P+Q+4*(E+P)+Q*N
  have hUs : 0 < uSmall := by dsimp [uSmall]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,hB,U,lt_min hUs (lt_min hUG.1 (lt_min hU0 (lt_min hUL hUE))),
    e,lt_min he0 (lt_min heL heE),(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn huIn hU eps heps he hIn a G ce
  have huS := hU.trans (min_le_left uSmall _)
  have huG := (hU.trans (min_le_right uSmall _)).trans (min_le_left UG _)
  have huMore := (hU.trans (min_le_right uSmall _)).trans (min_le_right UG _)
  have hu0 := huMore.trans (min_le_left U0 _)
  have huL := (huMore.trans (min_le_right U0 _)).trans (min_le_left UL UE)
  have huE := (huMore.trans (min_le_right U0 _)).trans (min_le_right UL UE)
  have he0' := he.trans_le (min_le_left e0 (min eL eE))
  have heL' := (he.trans_le (min_le_right e0 (min eL eE))).trans_le (min_le_left eL eE)
  have heE' := (he.trans_le (min_le_right e0 (min eL eE))).trans_le (min_le_right eL eE)
  have heps16 := heE'.trans_le he16
  have ha := uEps_neg heps
  have huIn1 : -1 < uIn := by rw [abs_of_neg huIn] at huG; linarith only [huG,hUG.2]
  have hGData := HG c hc uIn ⟨by rw [abs_of_neg huIn] at huG; linarith only [huG],huIn⟩ eps
    ⟨heps,lt_min heps16 ((bn01_between_iff huIn huIn1 heps).1 ⟨hIn,ha⟩)⟩
  have hTop := hGData.2.1 a ⟨hIn.le,le_rfl⟩
  have hClose := hGData.2.2
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hSh := rrP_parameterShifts hc0 hc1 heps.le heps16.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hSh.2.2.2.1])
  have hd1 : ce^2 < 1 := hSh.2.2.2.2.1.trans_lt hc1
  have hG0 := (r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := H0 c hc uIn huIn hu0 eps heps he0' hIn
  obtain ⟨D,hDB,hDG,hD,hdD,hConeD,hLapse⟩ := HL c hc uIn huIn huL eps heps heL' hIn
  change D.domainEps = G at hDG
  have hsD : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    rw [← hDG]
    exact D.solutionEps
  have hEq := r63b4_prescribedRegionI_eq hΛ ha hIn.le hTop hsD hs hdD hd
    (fun v hv => (hConeD v ⟨hIn.le,le_rfl,hv.1,hv.2⟩).1.trans
      (hCone v ⟨hIn.le,le_rfl,hv.1,hv.2⟩).1.symm)
    (fun v hv => (hConeD v ⟨hIn.le,le_rfl,hv.1,hv.2⟩).2.trans
      (hCone v ⟨hIn.le,le_rfl,hv.1,hv.2⟩).2.symm)
    (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le
      ((hRows _ ⟨hIn.le,le_rfl,hv.1,hv.2⟩).2.2.2.1))
  have hEr : EqOn D.radiusEps r G := fun p hp => (hEq p hp).2.1
  have hAux (p : ℝ × ℝ) (hp : p ∈ G) :
      (p.2-p.1)/4 ≤ D.radiusEps p ∧ D.radiusEps p ≤ p.2-p.1 ∧
      |partialV G D.radiusEps p| ≤ 1 ∧ |partialU G D.radiusEps p| ≤ 1 ∧
      D.OmegaEpsSq p ≤ A*(|p.1|/|p.2|)^(ce^2) ∧
      |partialV G D.OmegaEpsSq p| ≤ T*(|p.1|/|p.2|)^(ce^2)/|p.2| ∧
      |partialU G D.OmegaEpsSq p| ≤ A*(1+T)*(|p.1|/|p.2|)^(ce^2)/|p.1| := by
    obtain ⟨_,_,_,hvLo,hvHi,hrLo,hrHi,_,_,_,_,_,_,_,_,huBound,_,_,_,_,hΩ,_⟩ := hRows p hp
    obtain ⟨hUerr,_,_,_,hV⟩ := hLapse p hp
    have hΩD : D.OmegaEpsSq p ≤ A*(|p.1|/|p.2|)^(ce^2) := (hEq p hp).1 ▸ hΩ
    have hAbsU : |p.1| ≤ |uIn| := by
      rw [abs_of_neg ((hG0 hp).1.trans_lt (hG0 hp).2),abs_of_neg huIn]
      exact neg_le_neg hp.1
    have hUnit : |p.1| ≤ 1 := (hAbsU.trans huG).trans (hUG.2.trans (by norm_num))
    have huP : 0 ≤ p.2-p.1 := sub_nonneg.mpr (hG0 hp).1
    have hGapU : p.2-p.1 ≤ |p.1| := by
      rw [abs_of_neg ((hG0 hp).1.trans_lt (hG0 hp).2)]
      linarith only [(hG0 hp).2]
    have hS : A*uSmall ≤ 1/2 := by
      dsimp [uSmall]
      rw [mul_one_div]
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hA])
    have hScale : A*((p.2-p.1)*|p.1|) ≤ 1/2 := by
      apply le_trans _ hS
      apply mul_le_mul_of_nonneg_left _ hA.le
      calc
        _ ≤ (p.2-p.1)*1 := mul_le_mul_of_nonneg_left hUnit huP
        _ ≤ uSmall := by rw [mul_one]; exact hGapU.trans (hAbsU.trans huS)
    have hU' := huBound.trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le).trans hScale)
    have hUabs : |partialU G r p| ≤ 1 := by
      have h := abs_le.mp hU'
      exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have hIncoming := (r63b4_crudeFirstIncomingLapse (LocRi191.gtContU_solution_two hsD)
      hG0 hd1.le hT.le hp hUnit hΩD hUerr).2
    rw [hEr hp,partialV_congr hEr hp,partialU_congr hEr hp]
    exact ⟨hrLo,by linarith only [hrHi,huP],abs_le.mpr ⟨by linarith only [hvLo],
      by linarith only [hvHi]⟩,hUabs,hΩD,hV,hIncoming⟩
  have hK3 := r63b4_radiusFirstOnRegion hΛ ha hce hd1 hA.le hT.le
    (by positivity : 0 ≤ A*(1+T)) hE.le (LocRi191.gtContU_solution_two hsD) hdD hClose
    hAux (HE c eps uIn hc heps heE'.le huIn huE D hDB hDG hD)
  have hDen : 1 ≤ N*(1-ce^2) := by
    have hIdentity : N*(1-c^2) = 1 := by dsimp [N]; rw [hc]; field_simp; ring
    calc
      1 = N*(1-c^2) := hIdentity.symm
      _ ≤ N*(1-ce^2) := mul_le_mul_of_nonneg_left (sub_le_sub_left hSh.2.2.2.2.1 1) hN
  have hDiv : Q/(1-ce^2) ≤ Q*N := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (sub_pos.mpr hd1)).2 hDen) hQ
  have hE4 : 0 ≤ 4*(E+P) := by positivity
  have hQN : 0 ≤ Q*N := mul_nonneg hQ hN
  have hBP : P ≤ B := by dsimp only [B]; linarith
  have hBQ : Q ≤ B := by dsimp only [B]; linarith
  have hBE : 4*(E+P) ≤ B := by dsimp only [B]; linarith
  have hBQN : Q*N ≤ B := by dsimp only [B]; linarith
  refine ⟨D,hDB,hDG,hD,hdD,hConeD,?_⟩
  intro p hp r' X
  obtain ⟨h1,h2,h3,h4⟩ := hK3 p hp
  have hr0 := (hdD.1 p hp).1
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hBP (by positivity)),
    h2.trans (mul_le_mul_of_nonneg_right hBQ (by positivity)),
    h3.trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBE hr0) (by positivity)),
    h4.trans (mul_le_mul_of_nonneg_right (hDiv.trans hBQN) (abs_nonneg _))⟩

end CriticalCollapse.RrChainA
