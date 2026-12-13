module

public import CriticalCollapse.Proofs.RrChainA.RegionIFourthRowsSource
public import CriticalCollapse.Proofs.RrChainA.RadiusSource
public import CriticalCollapse.Proofs.RrChainA.CenterSource
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps B0 BnChainA

/-- RR-63-B on the prescribed Region I epsilon development. The bootstrap,
signed and unsigned pointwise estimates, and positive common-coordinate
radius derivative use the same fields. -/
theorem rr63b_source {n : ℕ} {Λ eta : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) :
    ∃ CS > 0, ∃ CL > 0, ∃ C > 0, ∃ CB > 0, ∃ CR > 0,
    ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    let uA := min U (bgSourceCutoff hn hΛ)
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ uA →
    ∀ eps : ℝ, 0 < eps → eps < min e (eps1 uIn) →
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
        (p.1 < p.2 → |partialU G (partialV G (partialV G (partialV G w))) p| ≤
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
        |D.OmegaEpsSq p-lapse ce p| ≤ CL*B₀+CL*lapse ce p*(if a < p.2 then A₀ p.2 else 0)) ∧
      (∀ p ∈ G,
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
        |partialU G (partialV G (partialV G (partialV G L))) p| ≤ C*X^(ce^2)/|p.2|^2) ∧
      (let β := (2-alphaEps c eps)/2
       let γ := fun p => D.OmegaEpsSq p / partialV G r p
       let EΔ := fun p : ℝ × ℝ =>
         (∫ t in p.1..p.2, (partialV G f (p.1,t))^2) +
         ∫ s in p.1..min p.2 a, (partialU G f (s,p.2))^2
       ∀ p ∈ G,
        let gap := p.2-p.1
        let x := |p.1|
        let X := x/|p.2|
        EΔ p ≤ gap*x^δ ∧
        |Real.log (γ p) - Real.log (gamma ce p)| ≤ x^β ∧
        |partialV G r p-1/2| ≤ x^β ∧
        (1/4 : ℝ) ≤ partialV G r p ∧ partialV G r p ≤ 3/4 ∧
        gap/4 ≤ r p ∧ r p ≤ 3*gap/4 ∧
        |r p-gap/2| ≤ x^β*gap ∧
        D.OmegaEpsSq p = γ p*partialV G r p ∧
        Real.exp (-1)*gamma ce p ≤ γ p ∧ γ p ≤ Real.exp 1*gamma ce p ∧
        |Real.log (2*partialV G r p)| ≤ CB*(gap^2*X^(ce^2)) ∧
        |Real.log (2*partialV G r p)| ≤ CB*x^(2-alphaEps c eps) ∧
        |partialV G r p-1/2| ≤ CB*(gap^2*X^(ce^2)) ∧
        |partialV G r p-1/2| ≤ CB*x^(2-alphaEps c eps) ∧
        |partialU G r p+1/2| ≤ CB*min (gap^2*X^(ce^2)) (gap*x) ∧
        |r p-gap/2| ≤ CB*min (gap^3*X^(ce^2)) (gap^2*x) ∧
        EΔ p ≤ CB*(gap*x^(2*δ)) ∧
        |Real.log (γ p) - Real.log (gamma ce p)| ≤ CB*x^(2-alphaEps c eps) ∧
        CB⁻¹*X^(ce^2) ≤ D.OmegaEpsSq p ∧ D.OmegaEpsSq p ≤ CB*X^(ce^2) ∧
        CB⁻¹*X^(ce^2) ≤ γ p ∧ γ p ≤ CB*X^(ce^2)) ∧
      let χ := fun p : ℝ × ℝ => (p.1,bnc01CommonCoordinate n (b0vC n Λ a) (b0Vchart n p.2))
      ∀ p ∈ G,
        let rb := bgSourceRadius hn hΛ uIn p
        let X := |p.1|/|p.2|
        partialV G r p ∈ Icc (1/4) (3/4) ∧
        0 < partialV (χ '' G) r (χ p) ∧
        -partialU G r p ∈ Icc (1/4) (3/4) ∧
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
        (p.1 < p.2 → 0 < rb ∧ 0 < r p ∧ r p/rb ∈ Icc (1/3) 3) ∧
        |partialV G r p-1/2| ≤ CR*(rb^2*X^(ce^2)) ∧
        CR*(rb^2*X^(ce^2)) ≤ CR*(rb^2*X^(c^2)) ∧
        |partialU G r p+1/2| ≤ CR*min (rb^2*X^(ce^2)) (rb*|p.1|) := by
  obtain ⟨CS,hCS,CL,hCL,C,hC,U4,hU4,e4,he4,hCap,H4⟩ := r63b4_source hn hΛ
  obtain ⟨CB,hCB,UB,hUB,eB,heB,_,HB⟩ := r63b3_source hn hΛ
  obtain ⟨CR,hCR,UR,hUR,_,_,_,_,eR,heR,_,_,HR⟩ := r63b5_source hn hΛ
  obtain ⟨_,_,_,_,UA,hUA,_,_,_,_,eA,heA,_,_,_⟩ := rr63a_source hn hΛ heta
  obtain ⟨US,hUS,eS,heS,heS16,HS⟩ := RrChainD.strip2G_sourceSeamBetween n hn hΛ
  let U := min U4 (min UB (min UR (min UA (min US (1/2)))))
  let e := min e4 (min eB (min eR (min eA eS)))
  refine ⟨CS,hCS,CL,hCL,C,hC,CB,hCB,CR,hCR,U,by dsimp [U]; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hCap,?_⟩
  intro uA c hc uIn hu hCut eps heps he a G ce
  have huAll : |uIn| ≤ U4 ∧ |uIn| ≤ UB ∧ |uIn| ≤ UR ∧ |uIn| ≤ UA ∧
      |uIn| ≤ US ∧ |uIn| ≤ 1/2 := by
    simpa only [U,le_min_iff] using hCut.trans (min_le_left U (bgSourceCutoff hn hΛ))
  obtain ⟨u4,uB,uR,_,uS,uHalf⟩ := huAll
  have heAll : eps < e4 ∧ eps < eB ∧ eps < eR ∧ eps < eA ∧ eps < eS := by
    simpa only [e,lt_min_iff] using he.trans_le (min_le_left e (eps1 uIn))
  obtain ⟨t4,tB,tR,_,tS⟩ := heAll
  have hi : uIn < a := ((bn01_between_iff hu (by rw [abs_of_neg hu] at uHalf; linarith) heps).2
    (he.trans_le (min_le_right e (eps1 uIn)))).1
  obtain ⟨D,hDB,hDG,hDBc,hd,hcone,hA,hScalar,hSigned,hRows⟩ := H4 c hc uIn hu u4 eps heps t4 hi
  obtain ⟨ΩB,rB,φB,hsB,hdB,hconeB,hBoot⟩ := HB c hc uIn hu uB eps heps tB hi
  obtain ⟨ΩR,rR,φR,hsR,hdR,hconeR,hRad⟩ := HR c hc uIn hu uR eps heps tR hi
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hDG
    rw [← hDG]
    exact D.solutionEps
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hEqB := r63b4_prescribedRegionI_eq hΛ (uEps_neg heps) hi.le D.hab hs hsB hd hdB
    (fun v hv => (hcone v (hEdge v hv)).1.trans (hconeB v (hEdge v hv)).1.symm)
    (fun v hv => (hcone v (hEdge v hv)).2.trans (hconeB v (hEdge v hv)).2.symm)
    (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le (hBoot _ (hEdge v hv)).2.2.2.1)
  have hEqR := r63b4_prescribedRegionI_eq hΛ (uEps_neg heps) hi.le D.hab hs hsR hd hdR
    (fun v hv => (hcone v (hEdge v hv)).1.trans (hconeR v (hEdge v hv)).1.symm)
    (fun v hv => (hcone v (hEdge v hv)).2.trans (hconeR v (hEdge v hv)).2.symm)
    (fun v hv => (by norm_num : (0:ℝ) < 1/3).trans_le (hRad _ (hEdge v hv)).1.1)
  have hEqBR : EqOn D.radiusEps rB G := fun p hp => (hEqB p hp).2.1
  have hEqRR : EqOn D.radiusEps rR G := fun p hp => (hEqR p hp).2.1
  have hEqF : EqOn (fun q => D.phiEps q-phi ce q) (fun q => φB q-phi ce q) G :=
    fun p hp => congrArg (fun y => y-phi ce p) (hEqB p hp).2.2
  refine ⟨D,hDB,hDG,hDBc,hd,hcone,hA,hScalar,hSigned,hRows,?_,?_⟩
  · intro β γ EΔ p hp
    have hContain := r63b3srcClipped_epsContainment7 (uEps_neg heps) hp
    have hEnergy : EΔ p =
        (∫ t in p.1..p.2, (partialV G (fun q => φB q-phi ce q) (p.1,t))^2) +
        ∫ s in p.1..min p.2 a, (partialU G (fun q => φB q-phi ce q) (s,p.2))^2 := by
      apply congrArg₂ (· + ·)
      · apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hp.2.2.1] at ht
        have hpt : (p.1,t) ∈ G := hContain
          (show (p.1,t) ∈ clippedDelta7 p.1 p.2 a from ⟨le_rfl,le_min ht.1 hp.2.1,ht.2⟩)
        exact congrArg (fun y : ℝ => y^2) (partialV_congr hEqF hpt)
      · apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le (le_min hp.2.2.1 hp.2.1)] at hs
        have hps : (s,p.2) ∈ G := hContain
          (show (s,p.2) ∈ clippedDelta7 p.1 p.2 a from ⟨hs.1,hs.2,le_rfl⟩)
        exact congrArg (fun y : ℝ => y^2) (partialU_congr hEqF hps)
    have hGamma : γ p = ΩB p / partialV G rB p := by
      dsimp only [γ]
      rw [(hEqB p hp).1,partialV_congr hEqBR hp]
    rw [hEnergy,hGamma,(hEqB p hp).1,hEqBR hp,partialV_congr hEqBR hp,partialU_congr hEqBR hp]
    exact hBoot p hp
  · intro χ
    obtain ⟨_,hSeam,hStar,_,_⟩ := HS uIn hu uS eps heps tS.le hi
    have hcSq : (cEps c eps)^2 = (cEps (b0c n) eps)^2 := by
      unfold cEps
      rw [mul_pow,mul_pow,hc,b0c_sq_eq n hn]
    have hCurve (s : ℝ) : vCurveEps c Λ eps s = vCurveEps (b0c n) Λ eps s := by
      simp only [vCurveEps,zEps,alphaEps,hcSq]
    have hχ : EqOn χ id G := by
      intro p hp
      have hc0 := (rrP_sourceParameterBounds hn hc).1
      have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith [tS.le.trans heS16])
        (sq_pos_iff.mp (by linarith only [hc0]))
      have hmono : vCurveEps c Λ eps p.1 ≤ vCurveEps c Λ eps a := by
        rw [rrP_curveFormula hce,rrP_curveFormula hce]
        have ha := uEps_neg heps
        have hAbs : |a| ≤ |p.1| := by
          rw [abs_of_neg ha,abs_of_neg (hp.2.1.trans_lt ha)]
          exact neg_le_neg hp.2.1
        exact neg_le_neg (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hAbs (by positivity)) (rrP_curveCoefficient_pos hΛ).le)
      have hv : p.2 ≤ b0vC n Λ a := by
        have hm : vCurveEps c Λ eps a ≤ b0vC n Λ a := by
          rw [hCurve a]
          exact hSeam.le
        exact (hp.2.2.2.trans hmono).trans hm
      exact Prod.ext rfl (bnc01_common_centre (by omega : 1 ≤ n) hStar hv)
    have hImage : χ '' G = G := by
      ext p
      constructor
      · rintro ⟨q,hq,rfl⟩
        simpa only [hχ hq,id_eq] using hq
      · intro hp
        exact ⟨p,hp,hχ hp⟩
    intro p hp
    rw [hImage,hχ hp,id_eq,hEqRR hp,partialV_congr hEqRR hp,partialU_congr hEqRR hp]
    obtain ⟨hSharp,hOrd,hU,hLow,hHigh,hRatio,hDV,hW,hDU⟩ := hRad p hp
    exact ⟨hOrd,(by norm_num : (0:ℝ) < 1/3).trans_le hSharp.1,hU,hLow,hHigh,hRatio,hDV,hW,hDU⟩

end CriticalCollapse.RrChainA
