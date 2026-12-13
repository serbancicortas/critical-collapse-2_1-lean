module

public import CriticalCollapse.Proofs.RrChainA.WeightedSecondRegionSource
public import CriticalCollapse.Proofs.RrChainA.ClosedThirdScalarForcingSource
public import CriticalCollapse.Proofs.RrChainA.ScalarThirdClosedSource
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarFirstSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe

/-- R63B-4, the scalar estimates of K1, K4, K5 and K6 on one prescribed
development. The weighted fourth mixed estimate is in wave order. -/
theorem r63b4_regionIScalar_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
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
      ∀ p ∈ G,
        let X := (|p.1|/|p.2|)^(ce^2)
        let HU := |p.1|^δ
        let HV := |p.1| *X+HU
        let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
        let W := |p.1|^(ce^2)*|p.2|^(-ce^2-1)
        let T := |p.1|^(ce^2+1)*|p.2|^(-ce^2-2)
        |f p| ≤ C*(r p*HU) ∧
        |F p| ≤ C*r p*X ∧
        (p.1 < p.2 → |partialU G (partialV G w) p| ≤ C*(Real.sqrt (r p)*X+HU/Real.sqrt (r p))) ∧
        |partialU G w p| ≤ C*Real.sqrt (r p)*HU ∧
        |partialV G w p| ≤ C*Real.sqrt (r p)*HV ∧
        |partialU G f p| ≤ C*HU ∧ |partialV G f p| ≤ C*HV ∧
        |F p| ≤ C*(r p)^2*Z ∧
        clippedEnergy7 G f p.1 p.2 a ≤ C*(r p)^5*Z^2 ∧
        |f p| ≤ C*min ((r p)^3*Z) ((r p)^2*Z*|p.2|) ∧
        |partialU G f p| ≤ C*min ((r p)^2*Z) (r p*Z*|p.2|) ∧
        |partialV G f p| ≤ C*(r p)^2*Z ∧
        |partialU G (partialV G f) p| ≤ C*r p*Z ∧
        |partialV G F p| ≤ C*r p*W ∧
        |partialU G (partialV G (partialV G w)) p| ≤ C*Real.sqrt (r p)*W ∧
        |partialV G (partialV G w) p| ≤ C*r p*Real.sqrt (r p)*W ∧
        |partialV G (partialV G f) p| ≤ C*r p*W ∧
        |partialU G (partialV G (partialV G f)) p| ≤ C*W ∧
        |partialV G (partialV G F) p| ≤ C*T ∧
        (p.1 < p.2 → |partialV G (partialV G (partialU G (partialV G w))) p| ≤
          C*T/Real.sqrt (r p)) ∧
        |partialV G (partialV G (partialV G f)) p| ≤ C*T := by
  obtain ⟨A,hA,UA,hUA,eA,heA,hCap,HA⟩ := r63b4_scalarFirst_source hn hΛ
  obtain ⟨B,hB,UB,hUB,eB,heB,_,HB⟩ := r63b4_improvedScalar_source hn hΛ
  obtain ⟨C₂,hC₂,U₂,hU₂,e₂,he₂,_,H₂⟩ := r63b4_scalarSecondClosed_source hn hΛ
  obtain ⟨P,hP,UP,hUP,eP,heP,_,HP⟩ := r63b4_scalarForcingV_source hn hΛ
  obtain ⟨W₂,hW₂,UW,hUW,eW,heW,_,HW⟩ := r63b4_weightedSecondClosed_source hn hΛ
  obtain ⟨F₂,hF₂,UF,hUF,eF,heF,_,HF⟩ := r63b4_thirdScalarForcingClosed_source hn hΛ
  obtain ⟨C₃,hC₃,U₃,hU₃,e₃,he₃,_,H₃⟩ := r63b4_scalarThirdClosed_source hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,_,HR⟩ := r63b3_source hn hΛ
  let U := min UA (min UB (min U₂ (min UP (min UW (min UF (min U₃ UR))))))
  let e := min eA (min eB (min e₂ (min eP (min eW (min eF (min e₃ eR))))))
  let C := A+B+C₂+P+W₂+F₂+C₃
  have hAll : A ≤ C ∧ B ≤ C ∧ C₂ ≤ C ∧ P ≤ C ∧ W₂ ≤ C ∧ F₂ ≤ C ∧ C₃ ≤ C := by
    dsimp [C]
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hA,hB,hC₂,hP,hW₂,hF₂,hC₃]
  refine ⟨C,by dsimp [C]; positivity,U,by dsimp [U]; positivity,
    e,by dsimp [e]; positivity,(min_le_left _ _).trans hCap,?_⟩
  intro c hc uIn hu hU eps he he' hi a G ce
  simp only [U,le_min_iff] at hU
  obtain ⟨hUA',hUB',hU₂',hUP',hUW',hUF',hU₃',hUR'⟩ := hU
  have he' : eps < eA ∧ eps < eB ∧ eps < e₂ ∧ eps < eP ∧ eps < eW ∧ eps < eF ∧ eps < e₃ ∧ eps < eR := by
    simpa only [e,lt_min_iff] using he'
  obtain ⟨heA',heB',he₂',heP',heW',heF',he₃',heR'⟩ := he'
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hW⟩ := HW c hc uIn hu hUW' eps he heW' hi
  obtain ⟨OA,rA,φA,hsA,hdA,hConeA,hFirst⟩ := HA c hc uIn hu hUA' eps he heA' hi
  obtain ⟨OB,rB,φB,hsB,hdB,hConeB,hImproved⟩ := HB c hc uIn hu hUB' eps he heB' hi
  obtain ⟨O₂,r₂,φ₂,hs₂,hd₂,hCone₂,hSecond⟩ := H₂ c hc uIn hu hU₂' eps he he₂' hi
  obtain ⟨OP,rP,φP,hsP,hdP,hConeP,_,_,hForcing⟩ := HP c hc uIn hu hUP' eps he heP' hi
  obtain ⟨DF,_,hDF,_,hdF,hConeF,hForce2⟩ := HF c hc uIn hu hUF' eps he heF' hi
  obtain ⟨D₃,_,hD₃,_,hd₃,hCone₃,hThird⟩ := H₃ c hc uIn hu hU₃' eps he he₃' hi
  obtain ⟨Ω,r,φ,hs,hd,hCone,hRows⟩ := HR c hc uIn hu hUR' eps he heR' hi
  have ha := uEps_neg he
  have hSol (E : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ)
      (hE : E.domainEps = G) : IsDoubleNullSolution 3 Λ G E.OmegaEpsSq E.radiusEps E.phiEps := by
    rw [← hE]
    exact E.solutionEps
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hUniq {O R P' : ℝ × ℝ → ℝ} (hS : IsDoubleNullSolution 3 Λ G O R P')
      (hD : HasCenterData G (phiCenterLog ce) O R P')
      (hC' : ∀ v, (a,v) ∈ G →
        R (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        P' (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :=
    r63b4_prescribedRegionI_eq hΛ ha hi.le D.hab hS hs hD hd
      (fun v hv => (hC' v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
      (fun v hv => (hC' v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
      (fun v hv => (by norm_num : (0:ℝ) < 1/4).trans_le ((hRows _ (hEdge v hv)).2.2.2.1))
  have hEqD := hUniq (hSol D hDG) hdD hConeD
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro rD f w F δ p hp X HU HV Z W T
  have hR₀ := (hdD.1 p hp).1
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hHU : 0 ≤ HU := by dsimp [HU]; positivity
  have hHV : 0 ≤ HV := by dsimp [HV]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hW₀ : 0 ≤ W := by dsimp [W]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have compare {O R Y : ℝ × ℝ → ℝ}
      (hEq : ∀ q ∈ G, O q = Ω q ∧ R q = r q ∧ Y q = φ q) :
      EqOn R rD G ∧ EqOn (fun q => Y q-phi ce q) f G ∧
      EqOn (weightedScalar R Y ce) w G ∧ EqOn (scalarForcing G R ce) F G := by
    have hr' : EqOn R rD G := fun q hq => (hEq q hq).2.1.trans (hEqD q hq).2.1.symm
    have hf' : EqOn (fun q => Y q-phi ce q) f G := fun q hq =>
      congrArg (fun y => y-phi ce q) ((hEq q hq).2.2.trans (hEqD q hq).2.2.symm)
    refine ⟨hr',hf',?_,?_⟩
    · intro q hq
      change Real.sqrt (R q)*(Y q-phi ce q) = Real.sqrt (rD q)*f q
      rw [hr' hq]
      exact congrArg (fun x => Real.sqrt (rD q)*x) (hf' hq)
    · intro q hq
      change scalarForcing G R ce q = scalarForcing G rD ce q
      unfold scalarForcing
      rw [hr' hq,partialU_congr hr' hq,partialV_congr hr' hq]
  obtain ⟨rAE,fAE,wAE,FAE⟩ := compare (hUniq hsA hdA hConeA)
  obtain ⟨rBE,fBE,_,FBE⟩ := compare (hUniq hsB hdB hConeB)
  obtain ⟨r₂E,f₂E,_,_⟩ := compare (hUniq hs₂ hd₂ hCone₂)
  obtain ⟨rPE,_,_,FPE⟩ := compare (hUniq hsP hdP hConeP)
  obtain ⟨rFE,_,wFE,FFE⟩ := compare (hUniq (hSol DF hDF) hdF hConeF)
  obtain ⟨_,f₃E,_,_⟩ := compare (hUniq (hSol D₃ hD₃) hd₃ hCone₃)
  have uu {g h : ℝ × ℝ → ℝ} (heq : EqOn g h G) : EqOn (partialU G g) (partialU G h) G :=
    fun _ hq => partialU_congr heq hq
  have vv {g h : ℝ × ℝ → ℝ} (heq : EqOn g h G) : EqOn (partialV G g) (partialV G h) G :=
    fun _ hq => partialV_congr heq hq
  obtain ⟨hA',hB',h₂',hP',hW',hF',h₃'⟩ := hAll
  obtain ⟨a0,aF,aW,aU,aV,au,av,_,_⟩ := hFirst p hp
  obtain ⟨bF,bE,b0,bu,bv,buv⟩ := hImproved p hp
  obtain ⟨c2v,c2u⟩ := hSecond p hp
  obtain ⟨w2u,w2v⟩ := hW p hp
  obtain ⟨f2,f2w⟩ := hForce2 p hp
  have pF := hForcing p hp
  have c3v := hThird p hp
  have hEng : clippedEnergy7 G (fun q => φB q-phi ce q) p.1 p.2 a =
      clippedEnergy7 G f p.1 p.2 a := by
    unfold clippedEnergy7
    have hContain := r63b3srcClipped_epsContainment7 ha hp
    congr 1
    · apply intervalIntegral.integral_congr
      intro s hsp
      rw [uIcc_of_le hp.2.2.1] at hsp
      have hsG : (p.1,s) ∈ G := hContain ⟨le_rfl,le_min hsp.1 hp.2.1,hsp.2⟩
      exact congrArg (fun x : ℝ => x^2) (vv fBE hsG)
    · apply intervalIntegral.integral_congr
      intro s hsp
      rw [uIcc_of_le (le_min hp.2.2.1 hp.2.1)] at hsp
      have hsG : (s,p.2) ∈ G := hContain ⟨hsp.1,hsp.2,le_rfl⟩
      exact congrArg (fun x : ℝ => x^2) (uu fBE hsG)
  change |(fun q => φA q-phi ce q) p| ≤ A*(rA p*HU) at a0
  rw [fAE hp,rAE hp] at a0
  change |scalarForcing G rA ce p| ≤ A*rA p*X at aF
  rw [FAE hp,rAE hp] at aF
  change |partialU G (weightedScalar rA φA ce) p| ≤ A*Real.sqrt (rA p)*HU at aU
  rw [uu wAE hp,rAE hp] at aU
  change |partialV G (weightedScalar rA φA ce) p| ≤ A*Real.sqrt (rA p)*HV at aV
  rw [vv wAE hp,rAE hp] at aV
  change |partialU G (fun q => φA q-phi ce q) p| ≤ A*HU at au
  change |partialV G (fun q => φA q-phi ce q) p| ≤ A*HV at av
  rw [uu fAE hp] at au
  rw [vv fAE hp] at av
  change |scalarForcing G rB ce p| ≤ B*(rB p)^2*Z at bF
  rw [FBE hp,rBE hp] at bF
  change clippedEnergy7 G (fun q => φB q-phi ce q) p.1 p.2 a ≤ B*(rB p)^5*Z^2 at bE
  rw [hEng,rBE hp] at bE
  change |(fun q => φB q-phi ce q) p| ≤ B*min ((rB p)^3*Z) ((rB p)^2*Z*|p.2|) at b0
  rw [fBE hp,rBE hp] at b0
  change |partialU G (fun q => φB q-phi ce q) p| ≤ B*min ((rB p)^2*Z) (rB p*Z*|p.2|) at bu
  rw [uu fBE hp,rBE hp] at bu
  change |partialV G (fun q => φB q-phi ce q) p| ≤ B*(rB p)^2*Z at bv
  rw [vv fBE hp,rBE hp] at bv
  change |partialU G (partialV G (fun q => φB q-phi ce q)) p| ≤ B*rB p*Z at buv
  rw [uu (vv fBE) hp,rBE hp] at buv
  change |partialV G (scalarForcing G rP ce) p| ≤ P*rP p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) at pF
  rw [vv FPE hp,rPE hp,mul_assoc] at pF
  change |partialV G (partialV G (fun q => φ₂ q-phi ce q)) p| ≤ C₂*r₂ p*|p.1|^(ce^2)*|p.2|^(-ce^2-1) at c2v
  rw [vv (vv f₂E) hp,r₂E hp,mul_assoc] at c2v
  change |partialU G (partialV G (partialV G (fun q => φ₂ q-phi ce q))) p| ≤ C₂*|p.1|^(ce^2)*|p.2|^(-ce^2-1) at c2u
  rw [uu (vv (vv f₂E)) hp,mul_assoc] at c2u
  change |partialV G (partialV G (scalarForcing G DF.radiusEps ce)) p| ≤ F₂*T at f2
  rw [vv (vv FFE) hp] at f2
  change |partialV G (partialV G (partialV G (fun q => D₃.phiEps q-phi ce q))) p| ≤ C₃*T at c3v
  rw [vv (vv (vv f₃E)) hp] at c3v
  have hSqrt := Real.sqrt_nonneg (rD p)
  have hRV : 0 ≤ rD p := hR₀
  have hZW : 0 ≤ rD p*W := mul_nonneg hRV hW₀
  have pFAssoc : |partialV G F p| ≤ P*(rD p*W) := by
    simpa only [W,mul_assoc] using pF
  have c2vAssoc : |partialV G (partialV G f) p| ≤ C₂*(rD p*W) := by
    simpa only [W,mul_assoc] using c2v
  refine ⟨a0.trans (mul_le_mul_of_nonneg_right hA' (mul_nonneg hRV hHU)),
    aF.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' hRV) hX),?_,
    aU.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' hSqrt) hHU),
    aV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' hSqrt) hHV),
    au.trans (mul_le_mul_of_nonneg_right hA' hHU),
    av.trans (mul_le_mul_of_nonneg_right hA' hHV),
    bF.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (sq_nonneg _)) hZ),
    bE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (pow_nonneg hRV _)) (sq_nonneg _)),
    b0.trans (mul_le_mul_of_nonneg_right hB' (le_min (by positivity) (by positivity))),
    bu.trans (mul_le_mul_of_nonneg_right hB' (le_min (by positivity) (by positivity))),
    bv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (sq_nonneg _)) hZ),
    buv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' hRV) hZ),
    (by simpa only [mul_assoc] using pFAssoc.trans (mul_le_mul_of_nonneg_right hP' hZW)),
    w2u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' hSqrt) hW₀),
    w2v.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW' hRV) hSqrt) hW₀),
    (by simpa only [mul_assoc] using c2vAssoc.trans (mul_le_mul_of_nonneg_right h₂' hZW)),
    c2u.trans (mul_le_mul_of_nonneg_right h₂' hW₀),
    f2.trans (mul_le_mul_of_nonneg_right hF' hT),?_,
    c3v.trans (mul_le_mul_of_nonneg_right h₃' hT)⟩
  · intro h
    have hh := aW h
    change |partialU G (partialV G (weightedScalar rA φA ce)) p| ≤
      A*(Real.sqrt (rA p)*X+HU/Real.sqrt (rA p)) at hh
    rw [uu (vv wAE) hp,rAE hp] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hA' (by positivity))
  · intro h
    have hh := f2w h
    change |partialV G (partialV G (partialU G (partialV G (weightedScalar DF.radiusEps DF.phiEps ce)))) p| ≤
      F₂*T/Real.sqrt (DF.radiusEps p) at hh
    rw [vv (vv (uu (vv wFE))) hp,rFE hp] at hh
    exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hF' hT) (Real.sqrt_nonneg _))

end CriticalCollapse.RrChainA
