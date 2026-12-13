module

public import CriticalCollapse.Proofs.RrChainA.RegionIScalarAssembly
public import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusFullSource
public import CriticalCollapse.Proofs.RrChainA.ThirdRadiusFullSource
public import CriticalCollapse.Proofs.RrChainA.FirstLapseFullSource
public import CriticalCollapse.Proofs.RrChainA.SecondLapseCrudeSource
public import CriticalCollapse.Proofs.RrChainA.SecondLapseForcingSource
public import CriticalCollapse.Proofs.RrChainA.ThirdLapseForcingSource
public import CriticalCollapse.Proofs.RrChainA.SecondLapseAbsoluteSource
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4 (RR-63B-STEPS §5.2): the uniform corrected Region I rows on a
single prescribed development. The fourth mixed scalar and lapse estimates
are expressed in wave order. -/
theorem r63b4_regionIRows_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ CS > 0, ∃ CL > 0, ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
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
      let f := fun q => D.phiEps q-phi ce q
      let w := weightedScalar r D.phiEps ce
      let F := scalarForcing G r ce
      let δ := (1-ce^2)*(3+2*ce^2)/2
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
        0 ≤ A₀ v ∧ A₀ v ≤ CL*eps*|a|^(2-c^2*(c^2+1))) ∧
      (∀ p ∈ G,
        let X := (|p.1|/|p.2|)^(ce^2)
        let HU := |p.1|^δ
        let HV := |p.1| *X+HU
        let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
        let W := |p.1|^(ce^2)*|p.2|^(-ce^2-1)
        let T := |p.1|^(ce^2+1)*|p.2|^(-ce^2-2)
        |f p| ≤ CS*(r p*HU) ∧
        |F p| ≤ CS*r p*X ∧
        (p.1 < p.2 → |partialU G (partialV G w) p| ≤ CS*(Real.sqrt (r p)*X+HU/Real.sqrt (r p))) ∧
        |partialU G w p| ≤ CS*Real.sqrt (r p)*HU ∧
        |partialV G w p| ≤ CS*Real.sqrt (r p)*HV ∧
        |partialU G f p| ≤ CS*HU ∧ |partialV G f p| ≤ CS*HV ∧
        |F p| ≤ CS*(r p)^2*Z ∧
        clippedEnergy7 G f p.1 p.2 a ≤ CS*(r p)^5*Z^2 ∧
        |f p| ≤ CS*min ((r p)^3*Z) ((r p)^2*Z*|p.2|) ∧
        |partialU G f p| ≤ CS*min ((r p)^2*Z) (r p*Z*|p.2|) ∧
        |partialV G f p| ≤ CS*(r p)^2*Z ∧
        |partialU G (partialV G f) p| ≤ CS*r p*Z ∧
        |partialV G F p| ≤ CS*r p*W ∧
        |partialU G (partialV G (partialV G w)) p| ≤ CS*Real.sqrt (r p)*W ∧
        |partialV G (partialV G w) p| ≤ CS*r p*Real.sqrt (r p)*W ∧
        |partialV G (partialV G f) p| ≤ CS*r p*W ∧
        |partialU G (partialV G (partialV G f)) p| ≤ CS*W ∧
        |partialV G (partialV G F) p| ≤ CS*T ∧
        (p.1 < p.2 → |partialV G (partialV G (partialU G (partialV G w))) p| ≤
          CS*T/Real.sqrt (r p)) ∧
        |partialV G (partialV G (partialV G f)) p| ≤ CS*T) ∧
      (∀ p ∈ G,
        let X := |p.1|/|p.2|
        let B₁ := |p.1|^((1-ce^2)*(3+2*ce^2)/2)*Real.sqrt X
        let B₁' := r p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2))
        let B₀ := r p*(|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2))
        let H₀ := if a < p.2 then H p.2 else 0
        |partialV G L p-(if a < p.2 then h₁ p.2 else 0)| ≤ CL*B₁ ∧
        |partialV G L p-(if a < p.2 then h₁ p.2 else 0)| ≤ CL*B₁' ∧
        |partialV G (partialV G L) p+Λ/2-(if a < p.2 then h₂ p.2 else 0)| ≤ CL*X^(ce^2+1) ∧
        |partialV G (partialV G (partialV G L)) p-(if a < p.2 then h₃ p.2 else 0)| ≤
          CL*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
        |partialV G L p| ≤ CL*B₁+(if a < p.2 then |h₁ p.2| else 0) ∧
        |partialV G L p| ≤ CL*B₁'+(if a < p.2 then |h₁ p.2| else 0) ∧
        |partialV G (partialV G L) p+Λ/2| ≤ CL*X^(ce^2+1)+(if a < p.2 then |h₂ p.2| else 0) ∧
        |partialV G (partialV G (partialV G L)) p| ≤
          CL*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2))+(if a < p.2 then |h₃ p.2| else 0) ∧
        |lapse ce p*(Real.exp (L p-H₀)-1)| ≤ CL*B₀ ∧
        |D.OmegaEpsSq p-lapse ce p| ≤ CL*B₀+CL*lapse ce p*(if a < p.2 then A₀ p.2 else 0) ∧
        (if a < p.2 then |h₁ p.2| else 0)*|p.2| ≤ CL*eps*|a|^(2-c^2*(c^2+1)) ∧
        (if a < p.2 then |h₂ p.2| else 0)*|p.2|^2 ≤ CL*eps*|a|^(2-c^2*(c^2+1))) ∧
      ∀ p ∈ G,
        let X := |p.1|/|p.2|
        let A := fun a' => if a < p.2 then a' p.2 else 0
        |partialU G L p| ≤ C*|p.1|^δ ∧
        C⁻¹*X^(ce^2) ≤ D.OmegaEpsSq p ∧ D.OmegaEpsSq p ≤ C*X^(ce^2) ∧
        |partialV G (fun q => Real.log (D.OmegaEpsSq q)) p| ≤ C/|p.2| ∧
        |partialV G D.OmegaEpsSq p| ≤ C*X^(ce^2)/|p.2| ∧
        |partialU G (partialV G (partialV G r)) p| ≤ C*X^(ce^2+1) ∧
        |partialV G (partialU G (partialU G r)) p| ≤ C*X^(ce^2) ∧
        |partialV G (partialV G r) p| ≤ C*r p*X^(ce^2+1) ∧
        |partialU G (partialU G r) p| ≤ C*|p.1| ∧
        |partialU G (partialV G (partialV G L)) p| ≤ C*|p.1|^(ce^2)*|p.2|^(-ce^2-1) ∧
        |partialV G (partialV G (fun q => Real.log (D.OmegaEpsSq q))) p| ≤ C/|p.2|^2 ∧
        |partialV G (partialV G D.OmegaEpsSq) p| ≤ C*X^(ce^2)/|p.2|^2 ∧
        |partialV G (partialV G D.OmegaEpsSq) p-partialV G (partialV G (lapse ce)) p| ≤
          C*X^(2*ce^2+3/2)+C*X^(ce^2)*(A (fun v => |h₂ v|+|h₁ v|/|v|+A₀ v/|v|^2)) ∧
        |partialV G (partialV G (partialV G r)) p| ≤ C*|p.1|^(ce^2+2)*|p.2|^(-ce^2-2) ∧
        |partialV G (partialV G (partialU G (partialV G L))) p| ≤ C*X^(ce^2)/|p.2|^2 := by
  obtain ⟨KS,hKS,US,hUS,eS,heS,hCap,HS⟩ := r63b4_regionIScalar_source hn hΛ
  obtain ⟨KL,hKL,UL,hUL,eL,heL,_,⟨HL,_⟩⟩ := rrF1L1_source hn hΛ
  obtain ⟨KR,hKR,UR,hUR,eR,heR,_,HR⟩ := r63b4_firstRadius_source hn hΛ
  obtain ⟨KT,hKT,UT,hUT,eT,heT,_,HT⟩ := r63b4_thirdRadius_source hn hΛ
  obtain ⟨KF,hKF,UF,hUF,eF,heF,_,HF⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨KB,hKB,UB,hUB,eB,heB,_,HB⟩ := r63b4_secondLapseCrude_source hn hΛ
  obtain ⟨KM,hKM,UM,hUM,eM,heM,_,HM⟩ := r63b4_secondLapseForcing_source hn hΛ
  obtain ⟨KN,hKN,UN,hUN,eN,heN,_,HN⟩ := r63b4_thirdLapseForcing_source hn hΛ
  obtain ⟨KP,hKP,UP,hUP,eP,heP,_,HP⟩ := r63b4_secondLapseAbsolute_source hn hΛ
  obtain ⟨KA,hKA,UA,hUA,eA,heA,_,HA⟩ := r63b3_source hn hΛ
  let U := min US (min UL (min UR (min UT (min UF (min UB (min UM (min UN (min UP (UA)))))))))
  let e := min eS (min eL (min eR (min eT (min eF (min eB (min eM (min eN (min eP (eA)))))))))
  let C := KR+KT+KF+KB+KM+KN+KP+KA
  have hRC : KR ≤ C := by dsimp only [C]; linarith only [hKT,hKF,hKB,hKM,hKN,hKP,hKA]
  have hTC : KT ≤ C := by dsimp only [C]; linarith only [hKR,hKF,hKB,hKM,hKN,hKP,hKA]
  have hFC : KF ≤ C := by dsimp only [C]; linarith only [hKR,hKT,hKB,hKM,hKN,hKP,hKA]
  have hBC : KB ≤ C := by dsimp only [C]; linarith only [hKR,hKT,hKF,hKM,hKN,hKP,hKA]
  have hMC : KM ≤ C := by dsimp only [C]; linarith only [hKR,hKT,hKF,hKB,hKN,hKP,hKA]
  have hNC : KN ≤ C := by dsimp only [C]; linarith only [hKR,hKT,hKF,hKB,hKM,hKP,hKA]
  have hPC : KP ≤ C := by dsimp only [C]; linarith only [hKR,hKT,hKF,hKB,hKM,hKN,hKA]
  have hAC : KA ≤ C := by dsimp only [C]; linarith only [hKR,hKT,hKF,hKB,hKM,hKN,hKP]
  refine ⟨KS,hKS,KL,hKL,C,by dsimp [C]; positivity,U,by dsimp [U]; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hCap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨uS,uL,uR,uT,uF,uB,uM,uN,uP,uA⟩ := hU
  have heAll : eps < eS ∧ eps < eL ∧ eps < eR ∧ eps < eT ∧ eps < eF ∧ eps < eB ∧ eps < eM ∧ eps < eN ∧ eps < eP ∧ eps < eA := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨tS,tL,tR,tT,tF,tB,tM,tN,tP,tA⟩ := heAll
  obtain ⟨D,hDB,hDG,hDc,hD,hCone,hScalar⟩ := HS c hc uIn hu uS eps he tS hi
  obtain ⟨DL,_,hDGL,_,hD_L,hConeL,hIntL,hRowsL⟩ := HL c hc uIn hu uL eps he tL hi
  obtain ⟨DR,_,hDGR,_,hD_R,hConeR,hRowsR⟩ := HR c hc uIn hu uR eps he tR hi
  obtain ⟨DT,_,hDGT,_,hD_T,hConeT,hRowsT⟩ := HT c hc uIn hu uT eps he tT hi
  obtain ⟨DF,_,hDGF,_,hD_F,hConeF,hRowsF⟩ := HF c hc uIn hu uF eps he tF hi
  obtain ⟨DB,_,hDGB,_,hD_B,hConeB,hRowsB⟩ := HB c hc uIn hu uB eps he tB hi
  obtain ⟨DM,_,hDGM,_,hD_M,hConeM,hRowsM⟩ := HM c hc uIn hu uM eps he tM hi
  obtain ⟨DN,_,hDGN,_,hD_N,hConeN,hRowsN⟩ := HN c hc uIn hu uN eps he tN hi
  obtain ⟨DP,_,hDGP,_,hD_P,hConeP,_,hRowsP⟩ := HP c hc uIn hu uP eps he tP hi
  obtain ⟨Ω,rA,φA,hSolA,hD_A,hConeA,hRowsA⟩ := HA c hc uIn hu uA eps he tA hi
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := tS.le.trans (hCap.trans
    ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)])))
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have ha := uEps_neg he
  have hG0 : G ⊆ D0 := (r63b3srcClipped_epsRegion8 hce ha).trans
    (regionK_subset_D0 (rrP_curveCoefficient_pos hΛ))
  have hSeam (p) (hp : p ∈ G) (hlt : a < p.2) :
      p.2 ∈ Icc a (epsilonSeam c Λ eps) :=
    (rrP_outgoingTransportSegment hΛ hce ha hp hlt.le).1
  let I := Icc a (epsilonSeam c Λ eps)
  have hEdge (v : ℝ) (hv : v ∈ I) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hSol (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G) : IsDoubleNullSolution 3 Λ G E.OmegaEpsSq E.radiusEps E.phiEps := by
    rw [← hE]
    exact E.solutionEps
  have hUniq (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G)
      (hD' : HasCenterData G (phiCenterLog ce) E.OmegaEpsSq E.radiusEps E.phiEps)
      (hTrace : ∀ v, (a,v) ∈ G →
        E.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        E.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ (uEps_neg he) hi.le D.hab (hSol E hE) hSolA hD' hD_A
      (fun v hv => (hTrace v (hEdge v hv)).1.trans (hConeA v (hEdge v hv)).1.symm)
      (fun v hv => (hTrace v (hEdge v hv)).2.trans (hConeA v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRowsA _ (hEdge v hv)).2.2.2.1))
  have hEqD := hUniq D hDG hD hCone
  have hEqΩ (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hEq : ∀ q ∈ G, E.OmegaEpsSq q = Ω q ∧ E.radiusEps q = rA q ∧ E.phiEps q = φA q) :
      EqOn E.OmegaEpsSq D.OmegaEpsSq G :=
    fun p hp => (hEq p hp).1.trans (hEqD p hp).1.symm
  have hEqR (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hEq : ∀ q ∈ G, E.OmegaEpsSq q = Ω q ∧ E.radiusEps q = rA q ∧ E.phiEps q = φA q) :
      EqOn E.radiusEps D.radiusEps G :=
    fun p hp => (hEq p hp).2.1.trans (hEqD p hp).2.1.symm
  have hLog (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hEq : EqOn E.OmegaEpsSq D.OmegaEpsSq G) :
      EqOn (fun q => Real.log (E.OmegaEpsSq q)) (fun q => Real.log (D.OmegaEpsSq q)) G :=
    fun p hp => congrArg Real.log (hEq hp)
  have hL (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hEq : EqOn E.OmegaEpsSq D.OmegaEpsSq G) :
      EqOn (logLapseError E.OmegaEpsSq ce) (logLapseError D.OmegaEpsSq ce) G :=
    fun p hp => congrArg (fun x => Real.log x-Real.log (lapse ce p)) (hEq hp)
  have uu {f g : ℝ × ℝ → ℝ} (h : EqOn f g G) : EqOn (partialU G f) (partialU G g) G :=
    fun _ hp => partialU_congr h hp
  have vv {f g : ℝ × ℝ → ℝ} (h : EqOn f g G) : EqOn (partialV G f) (partialV G g) G :=
    fun _ hp => partialV_congr h hp
  let j₁ (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ) := fun v =>
    eps*(2-eps)*(partialV E.domain (partialV E.domain E.radius) (a,v)/partialV E.domain E.radius (a,v))
  let j₂ (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ) := fun v =>
    eps*(2-eps)*(partialV E.domain (partialV E.domain (partialV E.domain E.radius)) (a,v)/
      partialV E.domain E.radius (a,v)-
      (partialV E.domain (partialV E.domain E.radius) (a,v)/partialV E.domain E.radius (a,v))^2)
  let J (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ) := fun v =>
    eps*(2-eps)*Real.log (2*partialV E.domain E.radius (a,v))
  have hJet (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hTrace : ∀ v, (a,v) ∈ G → E.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v)) :
      EqOn (J E) (J D) I ∧ EqOn (j₁ E) (j₁ D) I ∧ EqOn (j₂ E) (j₂ D) I := by
    have h := r63b4_backgroundConeRadiusJets_congr E D
      (fun v hv => (hTrace v (hEdge v hv)).trans (hCone v (hEdge v hv)).1.symm)
    refine ⟨?_,?_,?_⟩
    · intro v hv
      exact congrArg (fun x => eps*(2-eps)*Real.log (2*x)) (h v hv).1
    · intro v hv
      obtain ⟨h₁,h₂,_⟩ := h v hv
      dsimp [j₁]
      rw [h₁,h₂]
    · intro v hv
      obtain ⟨h₁,h₂,h₃⟩ := h v hv
      dsimp [j₂]
      rw [h₁,h₂,h₃]
  have hIntegral {f g : ℝ → ℝ} (h : EqOn f g I) {v : ℝ} (hv : v ∈ I) :
      (∫ w in a..v, |f w|) = ∫ w in a..v, |g w| := by
    apply intervalIntegral.integral_congr
    intro w hw
    rw [uIcc_of_le hv.1] at hw
    exact congrArg abs (h (show w ∈ I from ⟨hw.1,hw.2.trans hv.2⟩))
  have hJL := hJet DL (fun v hv => (hConeL v hv).1)
  have hJP := hJet DP (fun v hv => (hConeP v hv).1)
  refine ⟨D,hDB,hDG,hDc,hD,hCone,?_⟩
  intro r f w F δ L H h₁ h₂ I' h₃ A₀
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨_,eqAbs,hAbsNonneg,hAbsBound⟩ := hIntL v hv
    have eqA : (∫ t in a..v, |j₁ DL t|) = A₀ v := hIntegral hJL.2.1 hv
    have eqH : J DL v = H v := hJL.1 hv
    change (∫ t in a..v, |j₁ DL t|) = J DL v at eqAbs
    rw [eqA,eqH] at eqAbs
    refine ⟨r63b4_signedSeamIntegral D hv,eqAbs,?_,?_⟩
    · exact eqA ▸ hAbsNonneg
    · exact eqA ▸ hAbsBound
  · exact hScalar
  · intro p hp
    have hseam : a < p.2 → p.2 ∈ I := hSeam p hp
    have hite {f g : ℝ → ℝ} (h : EqOn f g I) :
        (if a < p.2 then f p.2 else 0) = (if a < p.2 then g p.2 else 0) := by
      split_ifs with hlt
      · exact h (hseam hlt)
      · rfl
    have hiteAbs {f g : ℝ → ℝ} (h : EqOn f g I) :
        (if a < p.2 then |f p.2| else 0) = (if a < p.2 then |g p.2| else 0) :=
      hite (fun _ ht => congrArg abs (h ht))
    have hArea : EqOn (fun v => ∫ t in a..v, |j₁ DL t|) A₀ I :=
      fun _ hv => hIntegral hJL.2.1 hv
    have hThird : EqOn (derivWithin (j₂ DL) I) h₃ I :=
      fun _ hv => derivWithin_congr hJL.2.2 (hJL.2.2 hv)
    have hEL := hEqΩ DL (hUniq DL hDGL hD_L hConeL)
    have hLL := hL DL hEL
    have h := hRowsL p hp
    dsimp only at h ⊢
    change |partialV G (logLapseError DL.OmegaEpsSq ce) p-(if a < p.2 then j₁ DL p.2 else 0)| ≤ KL*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) ∧
        |partialV G (logLapseError DL.OmegaEpsSq ce) p-(if a < p.2 then j₁ DL p.2 else 0)| ≤ KL*(DL.radiusEps p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2))) ∧
        |partialV G (partialV G (logLapseError DL.OmegaEpsSq ce)) p+Λ/2-(if a < p.2 then j₂ DL p.2 else 0)| ≤ KL*(|p.1|/|p.2|)^(ce^2+1) ∧
        |partialV G (partialV G (partialV G (logLapseError DL.OmegaEpsSq ce))) p-(if a < p.2 then derivWithin (j₂ DL) I p.2 else 0)| ≤
          KL*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2)) ∧
        |partialV G (logLapseError DL.OmegaEpsSq ce) p| ≤ KL*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|))+(if a < p.2 then |j₁ DL p.2| else 0) ∧
        |partialV G (logLapseError DL.OmegaEpsSq ce) p| ≤ KL*(DL.radiusEps p*(|p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)))+(if a < p.2 then |j₁ DL p.2| else 0) ∧
        |partialV G (partialV G (logLapseError DL.OmegaEpsSq ce)) p+Λ/2| ≤ KL*(|p.1|/|p.2|)^(ce^2+1)+(if a < p.2 then |j₂ DL p.2| else 0) ∧
        |partialV G (partialV G (partialV G (logLapseError DL.OmegaEpsSq ce))) p| ≤
          KL*(|p.1|^(ce^2+1)*|p.2|^(-ce^2-2))+(if a < p.2 then |derivWithin (j₂ DL) I p.2| else 0) ∧
        |lapse ce p*(Real.exp (logLapseError DL.OmegaEpsSq ce p-(if a < p.2 then J DL p.2 else 0))-1)| ≤ KL*(DL.radiusEps p*(|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2))) ∧
        |DL.OmegaEpsSq p-lapse ce p| ≤ KL*(DL.radiusEps p*(|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2)))+KL*lapse ce p*(if a < p.2 then (∫ t in a..p.2, |j₁ DL t|) else 0) ∧
        (if a < p.2 then |j₁ DL p.2| else 0)*|p.2| ≤ KL*eps*|a|^(2-c^2*(c^2+1)) ∧
        (if a < p.2 then |j₂ DL p.2| else 0)*|p.2|^2 ≤ KL*eps*|a|^(2-c^2*(c^2+1)) at h
    rw [vv hLL hp,vv (vv hLL) hp,vv (vv (vv hLL)) hp,hLL hp,hEL hp,
      hEqR DL (hUniq DL hDGL hD_L hConeL) hp,
      hite hJL.1,hite hJL.2.1,hite hJL.2.2,hite hThird,
      hiteAbs hJL.2.1,hiteAbs hJL.2.2,hiteAbs hThird,hite hArea] at h
    exact h
  · intro p hp X A
    have eF := hEqΩ DF (hUniq DF hDGF hD_F hConeF)
    have eB := hEqΩ DB (hUniq DB hDGB hD_B hConeB)
    have eM := hL DM (hEqΩ DM (hUniq DM hDGM hD_M hConeM))
    have eN := hL DN (hEqΩ DN (hUniq DN hDGN hD_N hConeN))
    have eP := hEqΩ DP (hUniq DP hDGP hD_P hConeP)
    have eR := hEqR DR (hUniq DR hDGR hD_R hConeR)
    have eT := hEqR DT (hUniq DT hDGT hD_T hConeT)
    obtain ⟨fU,_,_,fLog,fOmega⟩ := hRowsF p hp
    rw [uu (hL DF eF) hp] at fU
    rw [vv (hLog DF eF) hp] at fLog
    rw [vv eF hp] at fOmega
    obtain ⟨bLog,bOmega⟩ := hRowsB p hp
    rw [vv (vv (hLog DB eB)) hp] at bLog
    rw [vv (vv eB) hp] at bOmega
    obtain ⟨rvvu,ruuv,rvv,ruu⟩ := hRowsR p hp
    rw [uu (vv (vv eR)) hp] at rvvu
    rw [vv (uu (uu eR)) hp] at ruuv
    rw [vv (vv eR) hp,eR hp] at rvv
    rw [uu (uu eR) hp] at ruu
    have r3 := hRowsT p hp
    rw [vv (vv (vv eT)) hp] at r3
    have m2 := hRowsM p hp
    rw [uu (vv (vv eM)) hp] at m2
    have m3 := hRowsN p hp
    dsimp only at m3
    rw [vv (vv (uu (vv eN))) hp] at m3
    have ph := hRowsP p hp
    have hPTrace : (if a < p.2 then |j₂ DP p.2|+|j₁ DP p.2|/|p.2|+
        (∫ t in a..p.2, |j₁ DP t|)/|p.2|^2 else 0) =
        A (fun v => |h₂ v|+|h₁ v|/|v|+A₀ v/|v|^2) := by
      dsimp only [A]
      split_ifs with h
      · have hv : p.2 ∈ I := hSeam p hp h
        rw [hJP.2.1 hv,hJP.2.2 hv,hIntegral hJP.2.1 hv]
      · rfl
    change |partialV G (partialV G DP.OmegaEpsSq) p-partialV G (partialV G (lapse ce)) p| ≤
      KP*X^(2*ce^2+3/2)+KP*X^(ce^2)*
        (if a < p.2 then |j₂ DP p.2|+|j₁ DP p.2|/|p.2|+
          (∫ t in a..p.2, |j₁ DP t|)/|p.2|^2 else 0) at ph
    rw [vv (vv eP) hp,hPTrace] at ph
    have hNonneg : 0 ≤ A (fun v => |h₂ v|+|h₁ v|/|v|+A₀ v/|v|^2) := by
      dsimp only [A]
      split_ifs with h
      · have hArea : 0 ≤ A₀ p.2 :=
          intervalIntegral.integral_nonneg h.le (fun _ _ => abs_nonneg _)
        positivity
      · exact le_rfl
    have hr : 0 ≤ r p := (hD.1 p hp).1
    have hX : 0 ≤ X := by dsimp [X]; positivity
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,Olo,Ohi,_⟩ := hRowsA p hp
    change KA⁻¹*X^(ce^2) ≤ Ω p at Olo
    change Ω p ≤ KA*X^(ce^2) at Ohi
    rw [← (hEqD p hp).1] at Olo Ohi
    have hlo : C⁻¹*X^(ce^2) ≤ D.OmegaEpsSq p := Olo.trans' (by
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hKA hAC) (Real.rpow_nonneg hX _))
    have widen {B W : ℝ} (hB : B ≤ C) (hW : 0 ≤ W) : B*W ≤ C*W :=
      mul_le_mul_of_nonneg_right hB hW
    have widenDiv {B W V : ℝ} (hB : B ≤ C) (hW : 0 ≤ W) (hV : 0 ≤ V) :
        B*W/V ≤ C*W/V := div_le_div_of_nonneg_right (widen hB hW) hV
    refine ⟨fU.trans (widen hFC (by positivity)),hlo,
      Ohi.trans (widen hAC (by positivity)),
      fLog.trans (div_le_div_of_nonneg_right hFC (abs_nonneg _)),
      fOmega.trans (widenDiv hFC (by positivity) (abs_nonneg _)),
      rvvu.trans (widen hRC (by positivity)),
      ruuv.trans (widen hRC (by positivity)),?_,
      ruu.trans (widen hRC (abs_nonneg _)),?_ ,
      bLog.trans (div_le_div_of_nonneg_right hBC (by positivity)),
      bOmega.trans (widenDiv hBC (by positivity) (by positivity)),?_,?_,
      m3.trans (widenDiv hNC (by positivity) (by positivity))⟩
    · exact rvv.trans (mul_le_mul_of_nonneg_right (widen hRC hr) (by positivity))
    · exact m2.trans (mul_le_mul_of_nonneg_right (widen hMC (by positivity)) (by positivity))
    · exact ph.trans (add_le_add (widen hPC (by positivity))
        (mul_le_mul_of_nonneg_right (widen hPC (by positivity)) hNonneg))
    · exact r3.trans (mul_le_mul_of_nonneg_right (widen hTC (by positivity)) (by positivity))

end CriticalCollapse.RrChainA
