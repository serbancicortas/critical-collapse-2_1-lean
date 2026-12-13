module

public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteTraceJets
public import CriticalCollapse.Proofs.RrChainA.FirstLapseFullSource
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusFullSource
public import CriticalCollapse.Proofs.RrChainA.IncomingLapsePhysical
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow
public import CriticalCollapse.Proofs.RrChainB.CurveBasicData
public import CriticalCollapse.Proofs.RrChainB.I2MixedCentre
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData Elem LocRi191 Gcc258 RrChainA RrChainB B0 MiscBGB Ri211 DoubleNull GammaCe GarfExact Rij276

/-- RR64B-CLOSE §§4.3–4.5. The actual prescribed negative development
inherits the clean incoming log-lapse bound, the signed outgoing lapse
error, and the second incoming radius bound from the common Region I
solution, including on the finite matching edge. -/
theorem rr64b1_prescribedFiniteTraceJets {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ E > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0:ℝ) (min E (eps1 uIn)),
      let t := uEps eps
      let vCap := vCurveEps c Λ eps t
      let d := cEps c eps
      let I := regionIEps uIn t c Λ eps
      let a := phiCenterLog d
      uIn < t → t < vCap →
      ∀ X η : ℝ, ∀ (XL : ℝ → ℝ × ℝ × ℝ) (Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ),
      MixedData 3 Λ uIn t X η a XL Ω₀ r₀ φ₀ →
      ∀ M : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment M → I ⊆ M.domain →
      (∀ v ∈ Icc t vCap, M.radius (t,v) = bgSourceRadius hn hΛ uIn (t,v) ∧
        M.scalar (t,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,v))) →
      ∃ R : NonCollapsingSolutionData t vCap eps Λ,
        R.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ R.domainEps = I ∧
        EqOn M.lapse R.OmegaEpsSq I ∧ EqOn M.radius R.radiusEps I ∧ EqOn M.scalar R.phiEps I ∧
        ∀ p ∈ I,
          let δ := (1-d^2)*(3+2*d^2)/2
          let h₁ := fun v => eps*(2-eps)*
            (partialV R.domain (partialV R.domain R.radius) (t,v)/partialV R.domain R.radius (t,v))
          |partialU M.domain (fun q => Real.log (M.lapse q)) p| ≤ C*|p.1|^(-1:ℝ) ∧
          |partialU M.domain (partialU M.domain M.radius) p| ≤ C*|p.1| ∧
          |partialV M.domain (fun q => Real.log (M.lapse q)) p -
            partialV I (fun q => Real.log (GarfExact.lapse d q)) p -
              (if t < p.2 then h₁ p.2 else 0)| ≤ C*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) := by
  obtain ⟨_,_,U₀,hU₀,E₀,hE₀,_,H₀⟩ := r63b3_source hn hΛ
  obtain ⟨BL,hBL,UL,hUL,EL,hEL,_,HL⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨BR,hBR,UR,hUR,ER,hER,_,HR⟩ := r63b4_firstRadius_source hn hΛ
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨EI,hEI,_,HI⟩ := EpsChainB.firstStrip_perturbedIndexWindow (n:ℝ) hn'
  let U := min (min U₀ UL) (min UR 1)
  let E := min (min E₀ EL) (min ER EI)
  let C := 1+BL+BR
  refine ⟨C,by dsimp [C]; positivity,U,lt_min (lt_min hU₀ hUL) (lt_min hUR one_pos),
    E,lt_min (lt_min hE₀ hEL) (lt_min hER hEI),?_⟩
  intro c hc uIn hu eps he t vCap d I a hIn hTop X η XL Ω₀ r₀ φ₀ hMixed M hMax hCover hTrace
  have hU {x : ℝ} (hx : U ≤ x) : |uIn| ≤ x := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans hx
  have hE {x : ℝ} (hx : E ≤ x) : eps < x := he.2.trans_le ((min_le_left _ _).trans hx)
  have ht := uEps_neg he.1
  obtain ⟨Ω,r,φ,hSol,hCentre,hCone,hRows⟩ :=
    H₀ c hc uIn hu.2 (hU ((min_le_left _ _).trans (min_le_left _ _)))
      eps he.1 (hE ((min_le_left _ _).trans (min_le_left _ _))) hIn
  obtain ⟨DL,hDL,hIL,hCL,hCEL,hConeL,hRowsL⟩ :=
    HL c hc uIn hu.2 (hU ((min_le_left _ _).trans (min_le_right _ _)))
      eps he.1 (hE ((min_le_left _ _).trans (min_le_right _ _))) hIn
  obtain ⟨DR,_,hIR,_,hCER,hConeR,hRowsR⟩ :=
    HR c hc uIn hu.2 (hU ((min_le_right _ _).trans (min_le_left _ _)))
      eps he.1 (hE ((min_le_right _ _).trans (min_le_left _ _))) hIn
  have hc' : c^2 = 1-1/(2*(n:ℝ)) := by rw [hc]; field_simp [show (n:ℝ) ≠ 0 by positivity]
  obtain ⟨ha,ha₁,_,_,_⟩ := HI c hc' eps ⟨he.1.le,(hE ((min_le_right _ _).trans (min_le_right _ _))).le⟩
  have hd := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha)
  change DL.domainEps = I at hIL
  change DR.domainEps = I at hIR
  have hSolL : IsDoubleNullSolution 3 Λ I DL.OmegaEpsSq DL.radiusEps DL.phiEps := hIL ▸ DL.solutionEps
  have hSolR : IsDoubleNullSolution 3 Λ I DR.OmegaEpsSq DR.radiusEps DR.phiEps := hIR ▸ DR.solutionEps
  have hConeI (v : ℝ) (hv : v ∈ Icc t vCap) : (t,v) ∈ I := ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hSlope (v : ℝ) (hv : v ∈ Icc t vCap) : 0 < partialV I r (t,v) :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (hRows _ (hConeI v hv)).2.2.2.1
  have hEqL := r63b4_prescribedRegionI_eq hΛ ht hIn.le hTop hSolL hSol hCEL hCentre
    (fun v hv => (hConeL v (hConeI v hv)).1.trans (hCone v (hConeI v hv)).1.symm)
    (fun v hv => (hConeL v (hConeI v hv)).2.trans (hCone v (hConeI v hv)).2.symm) hSlope
  have hEqR := r63b4_prescribedRegionI_eq hΛ ht hIn.le hTop hSolR hSol hCER hCentre
    (fun v hv => (hConeR v (hConeI v hv)).1.trans (hCone v (hConeI v hv)).1.symm)
    (fun v hv => (hConeR v (hConeI v hv)).2.trans (hCone v (hConeI v hv)).2.symm) hSlope
  have hSlopeL (v : ℝ) (hv : v ∈ Icc t vCap) : 0 < partialV I DL.radiusEps (t,v) :=
    (DoubleNull.partialV_congr (fun p hp => (hEqL p hp).2.1) (hConeI v hv)).symm ▸ hSlope v hv
  have hSlopeR (v : ℝ) (hv : v ∈ Icc t vCap) : 0 < partialV I DR.radiusEps (t,v) :=
    (DoubleNull.partialV_congr (fun p hp => (hEqR p hp).2.1) (hConeI v hv)).symm ▸ hSlope v hv
  have hMcentre := rr63Dc2I2_mixedFullCentre hΛ ht hMixed M hMax
  have hTraceL (v : ℝ) (hv : v ∈ Icc t vCap) :
      M.radius (t,v) = DL.radiusEps (t,v) ∧ M.scalar (t,v) = DL.phiEps (t,v) :=
    ⟨(hTrace v hv).1.trans (hConeL v (hConeI v hv)).1.symm,
      (hTrace v hv).2.trans (hConeL v (hConeI v hv)).2.symm⟩
  have hFields := rr64b1_finiteTraceTransfer hΛ ht hIn.le hTop M hCover hMcentre hSolL hCEL hTraceL hSlopeL
  have hJetsL := rr64b1_finiteTraceJets hΛ ht hIn.le hTop M hCover hMcentre hSolL hCEL hTraceL hSlopeL
  have hJetsR := rr64b1_finiteTraceJets hΛ ht hIn.le hTop M hCover hMcentre hSolR hCER
    (fun v hv => ⟨(hTrace v hv).1.trans (hConeR v (hConeI v hv)).1.symm,
      (hTrace v hv).2.trans (hConeR v (hConeI v hv)).2.symm⟩) hSlopeR
  have hSolL₂ : IsDoubleNullSolution 2 Λ I DL.OmegaEpsSq DL.radiusEps DL.phiEps :=
    ⟨by norm_num,hSolL.2.1,hSolL.2.2.1.of_le (by norm_num),hSolL.2.2.2.1.of_le (by norm_num),
      hSolL.2.2.2.2.1.of_le (by norm_num),hSolL.2.2.2.2.2⟩
  have hI0 : I ⊆ D0 := by
    intro p hp
    have hP0 := hp.2.1.trans_lt ht
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hd hP0)⟩
  have hRef := GarfExact.garfExact_solution d 2 le_rfl
  have hRefL : ContDiffOn ℝ 2 (fun q => Real.log (GarfExact.lapse d q)) I :=
    (hRef.2.2.1.log (fun p hp => (hRef.2.2.2.2.2.1 p hp).ne')).mono hI0
  have hActL : ContDiffOn ℝ 2 (fun q => Real.log (DL.OmegaEpsSq q)) I :=
    hSolL₂.2.2.1.log (fun p hp => (hSolL₂.2.2.2.2.2.1 p hp).ne')
  refine ⟨DL,hDL,hIL,fun p hp => (hFields p hp).1,fun p hp => (hFields p hp).2.1,
    fun p hp => (hFields p hp).2.2.1,?_⟩
  intro p hp δ h₁
  have hXpos : 0 < |p.1| / |p.2| := div_pos
    (abs_pos.mpr ((hI0 hp).1.trans_lt (hI0 hp).2).ne) (abs_pos.mpr (hI0 hp).2.ne)
  have hPow := Real.rpow_pos_of_pos hXpos (d^2)
  have hΩ : DL.OmegaEpsSq p ≤ (DL.OmegaEpsSq p/(|p.1|/|p.2|)^(d^2)) * (|p.1|/|p.2|)^(d^2) :=
    (div_mul_cancel₀ (DL.OmegaEpsSq p) hPow.ne').ge
  have hpU : |p.1| ≤ 1 := by
    rw [abs_of_neg (hp.2.1.trans_lt ht)]
    have hSmall : -uIn ≤ 1 := by
      simpa only [abs_of_neg hu.2] using hU ((min_le_right _ _).trans (min_le_right _ _))
    exact (neg_le_neg hp.1).trans hSmall
  have hL := r63b4_crudeFirstIncomingLapse hSolL₂ hI0 ha₁.le hBL.le hp hpU hΩ (hRowsL p hp).1
  have hSigned := (hRowsL p hp).2.1
  change |partialV I (logLapseError DL.OmegaEpsSq d) p - (if t < p.2 then h₁ p.2 else 0)| ≤ _ at hSigned
  have hSub := DoubleNull.partialV_sub (hSolL.2.1 p hp)
    (hActL.differentiableOn (by norm_num) p hp) (hRefL.differentiableOn (by norm_num) p hp)
  change partialV I (logLapseError DL.OmegaEpsSq d) p = _ at hSub
  rw [hSub,← (hJetsL p hp).2.1] at hSigned
  refine ⟨?_,?_,hSigned.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity))⟩
  · rw [(hJetsL p hp).1,Real.rpow_neg_one]
    exact hL.1.trans (div_le_div_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _))
  · rw [(hJetsR p hp).2.2]
    exact (hRowsR p hp).2.2.2.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _))

end CriticalCollapse.RrChainD
