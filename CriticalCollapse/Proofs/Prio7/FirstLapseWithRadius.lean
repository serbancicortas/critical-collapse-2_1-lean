module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseSigned
public import CriticalCollapse.Proofs.Prio7.SourceScalarWithRadius
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarCarrier
public import CriticalCollapse.Proofs.RrChainA.FirstLapseCentreTransport
public import CriticalCollapse.Proofs.RrChainA.FirstLapseCrude
public import CriticalCollapse.Proofs.RrChainA.OutgoingLapseMajorant
public import CriticalCollapse.Proofs.RrChainA.AnomalyOnCone
public import CriticalCollapse.Proofs.RrChainA.AnomalyAbsorption
public import CriticalCollapse.Proofs.Prio7.ClippedFirstLapse
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.Prio7
open Set GarfExact NCData Elem Ri211 Ria279 Rij276 Rrx294 MiscBGB GammaCe RiEps RrChainA

/-- R63B-4 K2a–K2c and the signed first lapse row of RR-F1-L1,
on one prescribed development. The first anomaly is present only above
the seam. The lower radius rows from the same source solution remain
available for the next transport step. -/
theorem r63b4_firstLapseWithRadius {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let δ := (1-ce^2)*(3+2*ce^2)/2
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
      D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      (∀ p ∈ G,
        |p.1| ≤ 1 ∧ (p.2-p.1)/4 ≤ D.radiusEps p ∧ D.radiusEps p ≤ p.2-p.1 ∧
        |partialV G D.radiusEps p| ≤ 1 ∧ |partialU G D.radiusEps p| ≤ 1 ∧
        D.OmegaEpsSq p ≤ B*(|p.1|/|p.2|)^(ce^2)) ∧
      let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      ∀ p ∈ G,
        |partialU G L p| ≤ B*|p.1|^δ ∧
        |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤
          B*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) ∧
        |partialV G L p| ≤ B*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|))+
          (if a < p.2 then |h1 p.2| else 0) ∧
        |partialV G (fun q => Real.log (D.OmegaEpsSq q)) p| ≤ B/|p.2| ∧
        |partialV G D.OmegaEpsSq p| ≤ B*(|p.1|/|p.2|)^(ce^2)/|p.2| := by
  obtain ⟨Kscalar,hK0,F,hF,UA,hUA,eA,heA,heACap,HA⟩ := r63b4_sourceScalarWithRadius hn hΛ
  let A := Kscalar+F
  have hA : 0 < A := by dsimp [A]; positivity
  have hKA : Kscalar ≤ A := le_add_of_nonneg_right hF.le
  have hFA : F ≤ A := le_add_of_nonneg_left hK0.le
  obtain ⟨UC,hUC,eC,heC,_,HC⟩ := r63b4_sourceConeCarrier hn hΛ
  obtain ⟨B,hB,UL,hUL,eL,heL,heL16,HL⟩ := rrF1L1_firstSignedAboveSeam hn hΛ
  obtain ⟨Klo,hKlo,_,_,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  obtain ⟨UG,hUG,HG⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨M,hM,_,_,UH,hUH,_,HH⟩ := rrF1H_onPrescribedCone hn hΛ
  obtain ⟨W,hW,HW⟩ := rrF1L1_actualAbsorptionWeight hn hΛ
  let P := (1+A)*A
  let Q := P+|Λ|/2*A
  let N := 2*(n : ℝ)
  let C := B+Q*(max 1 Klo⁻¹+N)+P*(N+1)+2*A
  let J := C+(1+A)*(1+C+M*W)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC : 0 < C := by dsimp [C,N]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  let U := min UA (min UC (min UL (min UG UH)))
  refine ⟨J,hJ,U,lt_min hUA (lt_min hUC (lt_min hUL (lt_min hUG.1 hUH))),
    min eA (min eC eL),lt_min heA (lt_min heC heL),(min_le_left _ _).trans heACap,?_⟩
  intro c hc uIn huIn hU eps heps hE hIn a G ce δ
  have hUA' : |uIn| ≤ UA := hU.trans (min_le_left _ _)
  have hUC' : |uIn| ≤ UC := hU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUL' : |uIn| ≤ UL :=
    hU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hUG' : |uIn| ≤ UG :=
    hU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hUH' : |uIn| ≤ UH :=
    hU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hECut := hE.trans_le (min_le_right eA (min eC eL))
  have heL' := hECut.le.trans (min_le_right eC eL)
  have he16 := heL'.trans heL16
  have hIn1 : -1 < uIn := by rw [abs_of_neg huIn] at hUG'; linarith [hUG.2]
  have heps1 := (bn01_between_iff huIn hIn1 heps).1 ⟨hIn,uEps_neg heps⟩
  have huA : uIn ∈ Ico (-UA) (0:ℝ) := by
    rw [abs_of_neg huIn] at hUA'
    exact ⟨by linarith only [hUA'],huIn⟩
  obtain ⟨Ω,r,φ,hs,hd,hcone,HR,Hscalar⟩ := HA c hc uIn huA eps
    ⟨heps,lt_min (hE.trans_le (min_le_left _ _)) heps1⟩
  obtain ⟨D,hDB,hDG,hΩD,hrD,hφD,hD⟩ := HC c hc uIn huIn
    hUC' eps heps (hECut.trans_le (min_le_left _ _)) hIn Ω r φ hs hd hcone
  have hdD : HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps := by
    rwa [hΩD,hrD,hφD]
  have hConeD (v : ℝ) (hv : (a,v) ∈ G) :
      D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
      D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v)) := by
    rw [hrD,hφD]
    exact hcone v hv
  have hRows (p : ℝ × ℝ) (hp : p ∈ G) :
      |p.1| ≤ 1 ∧ D.OmegaEpsSq p ≤ A*(|p.1|/|p.2|)^(ce^2) ∧
      |partialU G (fun q => D.phiEps q-phi ce q) p| ≤ A*|p.1|^δ ∧
      |partialV G (fun q => D.phiEps q-phi ce q) p| ≤ A*(|p.1| *(|p.1|/|p.2|)^(ce^2)+|p.1|^δ) := by
    rw [hΩD,hφD]
    obtain ⟨hu1,hΩ,_⟩ := HR p hp
    have hΩ' := hΩ.trans (mul_le_mul_of_nonneg_right hKA (by positivity))
    have hD0 : G ⊆ D0 := fun q hq => by
      have hc' := (rrP_parameterShifts (rrP_sourceParameterBounds hn hc).1
        (rrP_sourceParameterBounds hn hc).2 heps.le he16).2.2.2.1
      have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hc'])
      exact ⟨hq.2.2.1,hq.2.2.2.trans_lt (vCurveEps_neg c Λ eps q.1 hΛ hce
        (hq.2.1.trans_lt (uEps_neg heps)))⟩
    refine ⟨hu1,hΩ',?_,?_⟩
    · by_cases hlt : p.1 < p.2
      · exact (Hscalar p hp hlt).2.2.2.2.2.1.trans
          (mul_le_mul_of_nonneg_right hFA (by positivity))
      · have hp' : p = (p.1,p.1) := Prod.ext rfl (le_antisymm (le_of_not_gt hlt) (hD0 hp).1)
        have hZ := Prio7.r63b4_centerScalarAndLapseFirst
          (LocRi191.gtContU_solution_two hs) hd hD0 (hp' ▸ hp)
        rw [show partialU G (fun q => φ q-phi ce q) p = 0 from
          (congrArg _ hp').trans hZ.2.1,abs_zero]
        positivity
    · by_cases hlt : p.1 < p.2
      · exact (Hscalar p hp hlt).2.2.2.2.2.2.trans
          (mul_le_mul_of_nonneg_right hFA (by positivity))
      · have hp' : p = (p.1,p.1) := Prod.ext rfl (le_antisymm (le_of_not_gt hlt) (hD0 hp).1)
        have hZ := Prio7.r63b4_centerScalarAndLapseFirst
          (LocRi191.gtContU_solution_two hs) hd hD0 (hp' ▸ hp)
        rw [show partialV G (fun q => φ q-phi ce q) p = 0 from
          (congrArg _ hp').trans hZ.2.2.1,abs_zero]
        positivity
  have H := HL c eps uIn hc heps heL' huIn hUL'
    D hDB hDG hD A hA.le A hA.le hRows
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc0 hc1 heps.le he16
  have hdlo : 1/2 ≤ ce^2 := by linarith only [hShift.2.2.2.1]
  have hdhi : ce^2 < 1 := hShift.2.2.2.2.1.trans_lt hc1
  let K := curveCoeffEps c Λ eps
  have hKlo' : Klo ≤ K := (HK c eps hc heps.le he16).1
  have hPow : K^(1/2-ce^2) ≤ max 1 Klo⁻¹ := by
    by_cases hK1 : 1 ≤ K
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hK1 (sub_nonpos.mpr hdlo)).trans (le_max_left _ _)
    · have hh := Real.rpow_le_rpow_of_exponent_ge (hKlo.trans_le hKlo')
        (le_of_not_ge hK1) (show (-1:ℝ) ≤ 1/2-ce^2 by linarith only [hdhi])
      rw [Real.rpow_neg_one] at hh
      exact hh.trans ((inv_anti₀ hKlo hKlo').trans (le_max_right _ _))
  have hN : 0 < N := by dsimp [N]; positivity
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos (mul_pos (sub_pos.mpr hdhi) (by positivity)) (by norm_num)
  have hDen : 1 ≤ N*(1-ce^2) := by
    have hx : 2*(n:ℝ)*(1-c^2) = 1 := by rw [hc]; field_simp; ring
    calc
      1 = N*(1-c^2) := hx.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hShift.2.2.2.2.1 1) hN.le
  have hdInv := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hdhi)).2 hDen
  have hδInv : δ⁻¹ ≤ N := by
    have hl : 1-ce^2 ≤ δ := by
      dsimp [δ]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hdhi.le) (sq_nonneg ce),hdhi]
    exact ((inv_anti₀ (sub_pos.mpr hdhi) hl)).trans hdInv
  have hC' : B+Q*K^(1/2-ce^2)+P/δ+2*A ≤ C := by
    have hCW : K^(1/2-ce^2) ≤ max 1 Klo⁻¹+N := hPow.trans
      (le_add_of_nonneg_right hN.le)
    have hδW : δ⁻¹ ≤ N+1 := hδInv.trans (le_add_of_nonneg_right zero_le_one)
    dsimp only [C]
    rw [div_eq_mul_inv P δ]
    gcongr
  have hCI : Q/(1-ce^2)+P+2*A ≤ C := by
    rw [div_eq_mul_inv]
    have hQW : (1-ce^2)⁻¹ ≤ max 1 Klo⁻¹+N :=
      hdInv.trans (le_add_of_nonneg_left (zero_le_one.trans (le_max_left _ _)))
    have hPW : 1 ≤ N+1 := by linarith only [hN]
    have hBoth := add_le_add (mul_le_mul_of_nonneg_left hQW hQ)
      (mul_le_mul_of_nonneg_left hPW hP)
    have hCPos : 0 ≤ B := hB.le
    dsimp only [C]
    linarith only [hBoth,hCPos]
  have hCe : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hdlo])
  have hG := r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := Λ) hCe (uEps_neg heps)
  have hK := rrP_curveCoefficient_pos (c := c) (eps := eps) hΛ
  have hG0 := hG.trans (regionK_subset_D0 hK)
  have hSol : IsDoubleNullSolution 2 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hDG
    rw [← hDG]
    exact LocRi191.gtContU_solution_two D.solutionEps
  have hceAbs : |ce| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg ce) zero_le_one,sq_abs,one_pow]
    exact hdhi.le
  have hClose := (HG c hc uIn ⟨by rw [abs_of_neg huIn] at hUG'; linarith,huIn⟩ eps
    ⟨heps,lt_min (hE.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans heL16))) heps1⟩).2.2
  let L := logLapseError D.OmegaEpsSq ce
  have hForce (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialU G (partialV G L) p| ≤
        Q*(|p.1|/|p.2|)^(ce^2)+P*|p.1|^(δ-1)+A*(|p.1|^δ*|p.1*p.2|^(-(1:ℝ)/2)) := by
    obtain ⟨hu,hΩ,hfU,hfV⟩ := hRows p hp
    exact Prio7.r63b4_firstLapseForcing hSol hG0 hceAbs hδ.le hA.le hp hu
      hfU (hfV.trans_eq (by ring)) hΩ
  obtain ⟨hAnom,_⟩ := HH c uIn eps hc huIn hUH' heps he16 D hDB hD
  have hCJ : C ≤ J := le_add_of_nonneg_right (by positivity)
  have hScale : 1+C+M*W ≤ J := by
    dsimp only [J]
    exact (le_mul_of_one_le_left (by positivity) (by linarith only [hA])).trans
      (le_add_of_nonneg_left hC.le)
  have hScaleA : A*(1+C+M*W) ≤ J := by
    dsimp only [J]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
      (le_add_of_nonneg_left hC.le)
  have hScaleOne : 1 ≤ 1+C+M*W := by
    linarith only [hC.le, show 0 ≤ M*W by positivity]
  have hKJ : Kscalar ≤ J := hKA.trans ((le_mul_of_one_le_right hA.le hScaleOne).trans hScaleA)
  refine ⟨D,hDB,hDG,hD,hdD,hConeD,?_,?_⟩
  · intro p hp
    rw [hrD,hΩD]
    obtain ⟨hu,hΩ,hr₁,hr₂,hv,hw⟩ := HR p hp
    exact ⟨hu,hr₁,hr₂,hv,hw,hΩ.trans (mul_le_mul_of_nonneg_right hKJ (by positivity))⟩
  intro _ h1 p hp
  let w := |p.1|^δ*Real.sqrt (|p.1|/|p.2|)
  have hW0 : 0 ≤ w := by dsimp [w]; positivity
  have hSeg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hUb := r63b4_firstIncomingLapseBound hSol hdD hG0 hdlo hdhi hQ hP hA.le p hp
    (hRows p hp).1 hSeg (fun t ht => hClose (hSeg t ⟨ht.1.le,ht.2.le⟩))
    (fun t ht => hForce _ (hSeg t ht))
  have hVb : |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤ C*w ∧
      |partialV G L p| ≤ C*w+(if a < p.2 then |h1 p.2| else 0) := by
    by_cases hpV : a < p.2
    · rw [ite_eq_left hpV,ite_eq_left hpV]
      obtain ⟨hS,hV⟩ := H p hp hpV
      have hCw := mul_le_mul_of_nonneg_right hC' hW0
      exact ⟨hS.trans hCw,hV.trans (add_le_add hCw le_rfl)⟩
    · rw [ite_eq_right hpV,ite_eq_right hpV,sub_zero,add_zero]
      have hAt := le_of_not_gt hpV
      have hHor (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (t,p.2) ∈ G := by
        have hv := (hG0 hp).2
        have hAbs : |t| ≤ |p.1| := by
          rw [abs_of_neg (ht.2.trans_lt hv), abs_of_neg ((hG0 hp).1.trans_lt hv)]
          exact neg_le_neg ht.1
        have hm := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg t) hAbs (by positivity : 0 ≤ ce^2+2)) hK.le
        refine ⟨hp.1.trans ht.1, ht.2.trans hAt,ht.2,?_⟩
        have he := hp.2.2.2
        change p.2 ≤ vCurveEps c Λ eps t
        rw [rrP_curveFormula hCe] at he ⊢
        linarith only [hm,he]
      have hBnd := r63b4_firstOutgoingLapseFromCentre hSol hdD hG hK hdlo hdhi
        hA.le hA.le hRows p hp hHor
      have hm : Q*K^(1/2-ce^2)+P/δ+2*A ≤ C := by linarith only [hC',hB]
      have hFinal := hBnd.trans (mul_le_mul_of_nonneg_right hm hW0)
      exact ⟨hFinal,hFinal⟩
  have hVpos : 0 < |p.2| := abs_pos.mpr (hG0 hp).2.ne
  have hAnomB : (if a < p.2 then |h1 p.2| else 0) ≤ M*W/|p.2| := by
    split_ifs with hv
    · have hMem := (rrP_outgoingTransportSegment hΛ hCe (uEps_neg heps) hp hv.le).1
      have hRaw := (hAnom p.2 hMem).2.2.2.2.1
      have hAbsorb := (HW c eps uIn hc heps he16 p hp).1.trans
        (HW c eps uIn hc heps he16 p hp).2
      rw [show -c^2-1 = -c^2 + (-1) by ring,
        Real.rpow_add hVpos,Real.rpow_neg_one] at hRaw
      calc
        _ ≤ M*(eps*|a|^(c^2+2)*|p.2|^(-c^2))/|p.2| := by
          convert hRaw using 1; ring
        _ ≤ _ := by
          gcongr
          exact hAbsorb.trans (by simpa using mul_le_of_le_one_right hW.le (he16.trans (by norm_num)))
    · positivity
  have hCrude := r63b4_crudeFirstOutgoingLapse hSol hG0 hdhi.le hC.le hp (hRows p hp).1
    (hRows p hp).2.1 (hVb.2.trans (add_le_add le_rfl hAnomB))
  have hJw := mul_le_mul_of_nonneg_right hCJ hW0
  exact ⟨hUb.trans (mul_le_mul_of_nonneg_right (hCI.trans hCJ) (by positivity)),
    hVb.1.trans hJw,hVb.2.trans (add_le_add hJw le_rfl),
    hCrude.1.trans (div_le_div_of_nonneg_right hScale hVpos.le),
    hCrude.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hScaleA (by positivity)) hVpos.le)⟩

end CriticalCollapse.Prio7
