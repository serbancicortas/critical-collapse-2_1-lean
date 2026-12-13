module

public import CriticalCollapse.Proofs.RrChainA.ThirdLapseSignedSource
public import CriticalCollapse.Proofs.RrChainA.ImprovedLapseConeSource
public import CriticalCollapse.Proofs.RrChainA.ConeRadiusJetCongr
public import CriticalCollapse.Proofs.RrChainA.AnomalyAbsoluteIntegral

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- RR-F1-L1 and R63B-4, the signed logarithmic estimates and the corrected
physical lapse at order zero on a single prescribed Region I development. -/
theorem rrF1L1_regionILapse_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ M > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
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
      let r := D.radiusEps
      let L := logLapseError D.OmegaEpsSq ce
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let h₁ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h₂ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      let I := Icc a (epsilonSeam c Λ eps)
      let h₃ := derivWithin h₂ I
      let A₀ := fun v => ∫ w in a..v, |h₁ w|
      (∀ v ∈ I, (∫ w in a..v, h₁ w) = H v ∧ A₀ v = H v ∧
        0 ≤ A₀ v ∧ A₀ v ≤ M*eps*|a|^(2-c^2*(c^2+1))) ∧
      ∀ p ∈ G,
        let X := |p.1|/|p.2|
        let B₁ := |p.1|^((1-ce^2)*(3+2*ce^2)/2)*Real.sqrt X
        let B₁' := r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2))
        let B₀ := r p*(|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2))
        let H₀ := if a < p.2 then H p.2 else 0
        |partialV G L p-(if a < p.2 then h₁ p.2 else 0)| ≤ M*B₁ ∧
        |partialV G L p-(if a < p.2 then h₁ p.2 else 0)| ≤ M*B₁' ∧
        |partialV G (partialV G L) p+Λ/2-(if a < p.2 then h₂ p.2 else 0)| ≤ M*X^(ce^2+1) ∧
        |partialV G (partialV G (partialV G L)) p-(if a < p.2 then h₃ p.2 else 0)| ≤
          M*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
        |lapse ce p*(Real.exp (L p-H₀)-1)| ≤ M*B₀ ∧
        |D.OmegaEpsSq p-lapse ce p| ≤ M*B₀+M*lapse ce p*(if a < p.2 then A₀ p.2 else 0) := by
  obtain ⟨J,hJ,C,hC,UI,hUI,eI,heI,hecap,HI⟩ := r63b4_improvedLapseCone_source hn hΛ
  obtain ⟨F,hF,UF,hUF,eF,heF,_,HF⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨S,hS,US,hUS,eS,heS,_,HS⟩ := rrF1L1_secondSigned_source hn hΛ
  obtain ⟨T,hT,UT,hUT,eT,heT,_,HT⟩ := rrF1L1_thirdSigned_source hn hΛ
  obtain ⟨A,hA,UA,hUA,_,HA⟩ := r63b4_absoluteSeamIntegral hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  let U := min UI (min UF (min US (min UT (min UA UR))))
  let e := min eI (min eF (min eS (min eT eR)))
  let M := J+F+S+T+A+C*(4*J)+16*C
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hM : 0 < M := by dsimp [M]; positivity
  have hJM : J ≤ M := by dsimp [M]; nlinarith only [hF,hS,hT,hA,hC₀,mul_nonneg hC₀.le hJ.le]
  have hFM : F ≤ M := by dsimp [M]; nlinarith only [hJ,hS,hT,hA,hC₀,mul_nonneg hC₀.le hJ.le]
  have hSM : S ≤ M := by dsimp [M]; nlinarith only [hJ,hF,hT,hA,hC₀,mul_nonneg hC₀.le hJ.le]
  have hTM : T ≤ M := by dsimp [M]; nlinarith only [hJ,hF,hS,hA,hC₀,mul_nonneg hC₀.le hJ.le]
  have hAM : A ≤ M := by dsimp [M]; nlinarith only [hJ,hF,hS,hT,hC₀,mul_nonneg hC₀.le hJ.le]
  have hCM : C*(4*J) ≤ M := by dsimp [M]; linarith only [hJ,hF,hS,hT,hA,hC₀]
  have h16M : 16*C ≤ M := by dsimp [M]; nlinarith only [hJ,hF,hS,hT,hA,mul_nonneg hC₀.le hJ.le]
  refine ⟨M,hM,U,by dsimp [U]; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hecap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUI',hUF',hUS',hUT',hUA',hUR'⟩ := hU
  have he' : eps < eI ∧ eps < eF ∧ eps < eS ∧ eps < eT ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heI',heF',heS',heT',heR'⟩ := he'
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := (heI'.le.trans hecap).trans
    ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have ha := uEps_neg he
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hOmega,hImproved⟩ := HI c hc uIn hu hUI' eps he heI' hi
  obtain ⟨DF,_,hDGF,_,hdF,hConeF,hFirst⟩ := HF c hc uIn hu hUF' eps he heF' hi
  obtain ⟨DS,_,hDGS,_,hdS,hConeS,hSecond⟩ := HS c hc uIn hu hUS' eps he heS' hi
  obtain ⟨DT,_,hDGT,_,hdT,hConeT,hThird⟩ := HT c hc uIn hu hUT' eps he heT' hi
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  let I := Icc a (epsilonSeam c Λ eps)
  have hEdge (v : ℝ) (hv : v ∈ I) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hSol (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G) : IsDoubleNullSolution 3 Λ G E.OmegaEpsSq E.radiusEps E.phiEps := by
    rw [← hE]
    exact E.solutionEps
  have hUniq (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G) (hD : HasCenterData G (phiCenterLog ce) E.OmegaEpsSq E.radiusEps E.phiEps)
      (hC' : ∀ v, (a,v) ∈ G →
        E.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        E.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le D.hab (hSol E hE) hs hD hd
      (fun v hv => (hC' v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
      (fun v hv => (hC' v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hEqD := hUniq D hDG hdD hConeD
  let h1 (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ) := fun v =>
    eps*(2-eps)*(partialV E.domain (partialV E.domain E.radius) (a,v)/partialV E.domain E.radius (a,v))
  let h2 (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ) := fun v =>
    eps*(2-eps)*(partialV E.domain (partialV E.domain (partialV E.domain E.radius)) (a,v)/
        partialV E.domain E.radius (a,v)-(partialV E.domain (partialV E.domain E.radius) (a,v)/
        partialV E.domain E.radius (a,v))^2)
  have traceEq (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hC' : ∀ v, (a,v) ∈ G → E.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v)) :=
    r63b4_backgroundConeRadiusJets_congr E D
      (fun v hv => (hC' v (hEdge v hv)).trans (hConeD v (hEdge v hv)).1.symm)
  have hL {E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ}
      (hEq : ∀ q ∈ G, E.OmegaEpsSq q = Ω q ∧ E.radiusEps q = r q ∧ E.phiEps q = φ q) :
      EqOn (logLapseError E.OmegaEpsSq ce) (logLapseError D.OmegaEpsSq ce) G :=
    fun p hp => congrArg (fun x => Real.log x-Real.log (lapse ce p))
      ((hEq p hp).1.trans (hEqD p hp).1.symm)
  have hLF := hL (hUniq DF hDGF hdF hConeF)
  have hLS := hL (hUniq DS hDGS hdS hConeS)
  have hLT := hL (hUniq DT hDGT hdT hConeT)
  have hF1 : EqOn (h1 DF) (h1 D) I := by
    intro v hv
    obtain ⟨j1,j2,_⟩ := traceEq DF (fun v hv => (hConeF v hv).1) v hv
    dsimp [h1]
    rw [j1,j2]
  have hS2 : EqOn (h2 DS) (h2 D) I := by
    intro v hv
    obtain ⟨j1,j2,j3⟩ := traceEq DS (fun v hv => (hConeS v hv).1) v hv
    dsimp [h2]
    rw [j1,j2,j3]
  have hT2 : EqOn (h2 DT) (h2 D) I := by
    intro v hv
    obtain ⟨j1,j2,j3⟩ := traceEq DT (fun v hv => (hConeT v hv).1) v hv
    dsimp [h2]
    rw [j1,j2,j3]
  have hT3 : EqOn (derivWithin (h2 DT) I) (derivWithin (h2 D) I) I :=
    fun _ hv => derivWithin_congr hT2 (hT2 hv)
  have hAbs := HA c uIn a (epsilonSeam c Λ eps) eps hc hu hUA' he.le
    (he16.trans (by norm_num)) D hDB hDBc
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro rD L H h₁ h₂ ID h₃ A₀
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨hh,hnon,hupper⟩ := hAbs v hv
    have hh' : A₀ v = H v := hh
    refine ⟨r63b4_signedSeamIntegral D hv,hh',by rw [hh']; exact hnon,?_⟩
    rw [hh']
    exact hupper.trans (by gcongr)
  intro p hp X B₁ B₁' B₀ H₀
  have hite {f g : ℝ → ℝ} (heq : EqOn f g I) :
      (if a < p.2 then f p.2 else 0) = (if a < p.2 then g p.2 else 0) := by
    by_cases h : a < p.2
    · simpa only [h,ite_true] using heq (rrP_outgoingTransportSegment hΛ hce ha hp h.le).1
    · simp only [h,ite_false]
  have rowF := (hFirst p hp).2.1
  change |partialV G (logLapseError DF.OmegaEpsSq ce) p-(if a < p.2 then h1 DF p.2 else 0)| ≤ F*B₁ at rowF
  rw [partialV_congr hLF hp,hite hF1] at rowF
  have rowS := (hSecond p hp).1
  change |partialV G (partialV G (logLapseError DS.OmegaEpsSq ce)) p+Λ/2-
    (if a < p.2 then h2 DS p.2 else 0)| ≤ S*X^(ce^2+1) at rowS
  rw [partialV_congr (fun _ hq => partialV_congr hLS hq) hp,hite hS2] at rowS
  have rowT := (hThird p hp).1
  change |partialV G (partialV G (partialV G (logLapseError DT.OmegaEpsSq ce))) p-
    (if a < p.2 then derivWithin (h2 DT) I p.2 else 0)| ≤
      T*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) at rowT
  rw [partialV_congr (fun _ hq => partialV_congr (fun _ hx => partialV_congr hLT hx) hq) hp,hite hT3] at rowT
  obtain ⟨hImp,hZero,hPhysical⟩ := hImproved p hp
  have hr₀ := (hdD.1 p hp).1
  have hH₀ : 0 ≤ H₀ := by
    by_cases h : a < p.2
    · simpa only [H₀,h,ite_true] using (hAbs p.2 (rrP_outgoingTransportSegment hΛ hce ha hp h.le).1).2.1
    · simp only [H₀,h,ite_false,le_refl]
  have hA₀ : |H₀| = (if a < p.2 then A₀ p.2 else 0) := by
    rw [abs_of_nonneg hH₀]
    exact (hite (fun _ hv => (hAbs _ hv).1)).symm
  have hp0 : p ∈ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ)) hp
  have hu0 := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hv0 := abs_pos.mpr hp0.2.ne
  have hGar := (garfExact_solution ce 2 le_rfl).2.2.2.2.2.1 p hp0
  have hΩ := (hSol D hDG).2.2.2.2.2.1 p hp
  have hRen := mul_pos hΩ (Real.exp_pos (-H₀))
  have hRenUpper : D.OmegaEpsSq p*Real.exp (-H₀) ≤ C*X^(ce^2) :=
    (mul_le_of_le_one_right hΩ.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH₀))).trans (hOmega p hp)
  have hGarUpper := (GarfEight.garfEight_lapseSize ce hp0).2.2.1.trans
    (le_mul_of_one_le_left (by positivity : 0 ≤ X^(ce^2)) hC)
  have hLogRen : Real.log (D.OmegaEpsSq p*Real.exp (-H₀))-Real.log (lapse ce p) = L p-H₀ := by
    rw [Real.log_mul hΩ.ne' (Real.exp_pos _).ne',Real.log_exp]
    change Real.log (D.OmegaEpsSq p) + -H₀ - Real.log (lapse ce p) =
      Real.log (D.OmegaEpsSq p)-Real.log (lapse ce p)-H₀
    ring
  have hExp : D.OmegaEpsSq p*Real.exp (-H₀) = lapse ce p*Real.exp (L p-H₀) := by
    rw [← hLogRen,Real.exp_sub,Real.exp_log hRen,Real.exp_log hGar]
    field_simp
  have hRenBound := ribB15_lapse_of_log hRen hGar hRenUpper hGarUpper
  rw [hLogRen,hExp,← mul_sub_one] at hRenBound
  have hImp' : |partialV G L p-(if a < p.2 then h₁ p.2 else 0)| ≤ J*B₁' := by
    convert hImp using 1
    dsimp [B₁',rD]
    ring
  have hB₁' : 0 ≤ B₁' := by dsimp [B₁']; positivity
  refine ⟨rowF.trans (mul_le_mul_of_nonneg_right hFM (by dsimp [B₁,X]; positivity)),
    hImp'.trans (mul_le_mul_of_nonneg_right hJM hB₁'),
    rowS.trans (mul_le_mul_of_nonneg_right hSM (by positivity)),
    rowT.trans (mul_le_mul_of_nonneg_right hTM (by positivity)),?_,?_⟩
  · calc
      _ ≤ C*X^(ce^2)*|L p-H₀| := hRenBound
      _ ≤ C*X^(ce^2)*(4*J*rD p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2+1/2))) :=
        mul_le_mul_of_nonneg_left hZero (by positivity)
      _ = (C*(4*J))*B₀ := by
        dsimp [B₀,X]
        linear_combination C*(4*J)*rD p*ribB15_lapse_weight (d := ce^2) hu0 hv0
      _ ≤ M*B₀ := mul_le_mul_of_nonneg_right hCM (by dsimp [B₀]; positivity)
  · have hPhysical' : |D.OmegaEpsSq p-lapse ce p| ≤ C*(4*J)*B₀+16*C*lapse ce p*|H₀| := by
      convert hPhysical using 1
      dsimp [B₀,rD]
      ring
    rw [hA₀] at hPhysical'
    have hApos : 0 ≤ (if a < p.2 then A₀ p.2 else 0) := hA₀ ▸ abs_nonneg _
    exact hPhysical'.trans (add_le_add (mul_le_mul_of_nonneg_right hCM (by dsimp [B₀]; positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16M hGar.le) hApos))

end CriticalCollapse.RrChainA
