module

public import CriticalCollapse.Proofs.Prio7.ImprovedScalarLapse
public import CriticalCollapse.Proofs.Prio7.ConstructedFirstRadius
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact NCData Elem Ri211 Ria279 Rrx294 GammaCe MiscBGB Rij276 RrChainA

/-- R63B-4 (Table T2-6). The unchanged cone data identify the actual second
outgoing radius derivatives on the entire closed characteristic interval. -/
private theorem coneRadiusSecondEq {a b eps Λ : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) {v : ℝ} (hv : v ∈ Icc a b) :
    partialV D.domainEps (partialV D.domainEps D.radiusEps) (a,v) =
      partialV D.domain (partialV D.domain D.radius) (a,v) := by
  have hB := (contDiffOn_partialV (n := 1)
    (D.solution.2.2.2.1.of_le (by norm_num)) D.solution.2.1).differentiableOn one_ne_zero
  have hE := (contDiffOn_partialV (n := 1)
    (D.solutionEps.2.2.2.1.of_le (by norm_num)) D.solutionEps.2.1).differentiableOn one_ne_zero
  simpa only [one_mul] using partialV_eq_of_scaled_cone_data D.hab D.cone D.coneEps hB hE
    (c := 1) (fun w hw => by simpa only [one_mul] using D.dRadius_eq hw) hv

/-- R63B-4 (RR-63B-STEPS §5.2, K1–K4). The first-order scalar and lapse
rows, radius jet rows, and improved scalar and lapse rows hold on one prescribed
development. The cone and epsilon cutoffs are common to the rows. -/
theorem r63b4_constructedFirstAndImprovedRows {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ BOut > 0, ∃ C > 0, ∃ D₁ > 0, ∃ Q > 0, ∃ T > 0,
    ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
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
      let Ω := D.OmegaEpsSq
      let r := D.radiusEps
      let φ := D.phiEps
      let δ := (1-ce^2)*(3+2*ce^2)/2
      (∀ p ∈ G, p.1 < p.2 →
        |φ p-GarfExact.phi ce p| ≤ BOut*r p*|p.1|^δ ∧
        |scalarForcing G r ce p| ≤ B*r p*(|p.1| /|p.2|)^(ce^2) ∧
        |partialU G (partialV G (weightedScalar r φ ce)) p| ≤
          B*(Real.sqrt (r p)*(|p.1| /|p.2|)^(ce^2)+|p.1|^δ/Real.sqrt (r p)) ∧
        |partialU G (weightedScalar r φ ce) p| ≤ BOut*Real.sqrt (r p)*|p.1|^δ ∧
        |partialV G (weightedScalar r φ ce) p| ≤
          BOut*Real.sqrt (r p)*(|p.1| *(|p.1| /|p.2|)^(ce^2)+|p.1|^δ) ∧
        |partialU G (fun q => φ q-GarfExact.phi ce q) p| ≤ BOut*|p.1|^δ ∧
        |partialV G (fun q => φ q-GarfExact.phi ce q) p| ≤
          BOut*(|p.1| *(|p.1| /|p.2|)^(ce^2)+|p.1|^δ)) ∧
      (let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      ∀ p ∈ G,
        let r := D.radiusEps
        let X := |p.1|/|p.2|
        |partialU G L p| ≤ C*|p.1|^δ ∧
        |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤ C*(|p.1|^δ*Real.sqrt X) ∧
        |partialV G L p| ≤ C*(|p.1|^δ*Real.sqrt X)+(if a < p.2 then |h1 p.2| else 0) ∧
        |partialV G (fun q => Real.log (D.OmegaEpsSq q)) p| ≤ C/|p.2| ∧
        |partialV G D.OmegaEpsSq p| ≤ C*X^(ce^2)/|p.2| ∧
        |partialU G (partialV G (partialV G r)) p| ≤ D₁*X^(ce^2+1) ∧
        |partialV G (partialU G (partialU G r)) p| ≤ D₁*X^(ce^2) ∧
        |partialV G (partialV G r) p| ≤ D₁*r p*X^(ce^2+1) ∧
        |partialU G (partialU G r) p| ≤ D₁*|p.1|) ∧
      ((∀ p ∈ G,
        let r := D.radiusEps
        let X := (|p.1|/|p.2|)^(ce^2)
        (p.2-p.1)/4 ≤ r p ∧ 0 ≤ partialV G r p ∧ partialU G r p ≤ 0 ∧
        r p ≤ |p.1| ∧ (r p)^2*X ≤ 1 ∧ Q⁻¹*X ≤ D.OmegaEpsSq p ∧ D.OmegaEpsSq p ≤ Q*X) ∧
      ∀ p ∈ G,
        let r := D.radiusEps
        let f := fun q => D.phiEps q-phi ce q
        let Z := |p.1|^(ce^2-1/2)*|p.2|^(-ce^2-1/2)
        |scalarForcing G r ce p| ≤ Q*(r p)^2*Z ∧
        clippedEnergy7 G f p.1 p.2 a ≤ Q*improvedWeight (ce^2) r p ∧
        |f p| ≤ Q*min ((r p)^3*Z) ((r p)^2*Z*|p.2|) ∧
        |partialU G f p| ≤ Q*min ((r p)^2*Z) (r p*Z*|p.2|) ∧
        |partialV G f p| ≤ Q*(r p)^2*Z ∧
        |partialU G (partialV G f) p| ≤ Q*r p*Z) ∧
      (let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let H := fun v => if a < v then eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v)) else 0
      ∀ p ∈ G,
        let r := D.radiusEps p
        let Z := |p.1|^(ce^2+1/2)*|p.2|^(-ce^2-1/2)
        |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤ T*r*Z ∧
        |partialV G L p| ≤ T*r*Z+(if a < p.2 then |h1 p.2| else 0) ∧
        |D.OmegaEpsSq p-lapse ce p| ≤
          T*(r*|p.1|^(2*ce^2+1/2)*|p.2|^(-2*ce^2+1/2)+lapse ce p*|H p.2|)) := by
  obtain ⟨B,hB,BOut,hBOut,U₀,hU₀,e₀,he₀,heCap,H₀⟩ := r63b4_sourceScalarWithRadius hn hΛ
  obtain ⟨C,hC,D₁,hD₁,U₁,hU₁,e₁,he₁,_,H₁⟩ := r63b4_constructedFirstRadiusAndLapse hn hΛ
  obtain ⟨Q,hQ,U₂,hU₂,e₂,he₂,_,H₂⟩ := r63b4_constructedImprovedScalarRows hn hΛ
  obtain ⟨T,hT,U₃,hU₃,e₃,he₃,_,H₃⟩ := r63b4_constructedImprovedLapseRows hn hΛ
  let U := min U₀ (min U₁ (min U₂ (min U₃ (1/2))))
  let e := min e₀ (min e₁ (min e₂ e₃))
  refine ⟨B,hB,BOut,hBOut,C,hC,D₁,hD₁,Q,hQ,T,hT,U,
    lt_min hU₀ (lt_min hU₁ (lt_min hU₂ (lt_min hU₃ (by norm_num)))),
    e,lt_min he₀ (lt_min he₁ (lt_min he₂ he₃)),(min_le_left _ _).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce
  have hCuts : -U₀ ≤ uIn ∧ -U₁ ≤ uIn ∧ -U₂ ≤ uIn ∧ -U₃ ≤ uIn ∧ -(1/2:ℝ) ≤ uIn := by
    have h := neg_le_neg hu.1
    simp only [U,neg_neg,le_min_iff] at h
    exact ⟨by linarith only [h.1],by linarith only [h.2.1],
      by linarith only [h.2.2.1],by linarith only [h.2.2.2.1],by linarith only [h.2.2.2.2]⟩
  obtain ⟨hu₀,hu₁,hu₂,hu₃,huHalf⟩ := hCuts
  have huNeg : -1 < uIn := by linarith only [huHalf]
  have hE : eps < e₀ ∧ eps < e₁ ∧ eps < e₂ ∧ eps < e₃ ∧ eps < eps1 uIn := by
    have h := he.2
    simp only [e,lt_min_iff] at h
    exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩
  obtain ⟨he₀',he₁',he₂',he₃',heIn⟩ := hE
  have ha := uEps_neg he.1
  have hIn := ((bn01_between_iff hu.2 huNeg he.1).2 heIn).1
  obtain ⟨Ω₀,r₀,φ₀,hs₀,hd₀,hCone₀,_,hK1⟩ :=
    H₀ c hc uIn ⟨hu₀,hu.2⟩ eps ⟨he.1,lt_min he₀' heIn⟩
  obtain ⟨Dfirst,_,hGfirst,_,hdFirst,hConeFirst,hK23⟩ :=
    H₁ c hc uIn ⟨hu₁,hu.2⟩ eps ⟨he.1,lt_min he₁' heIn⟩
  obtain ⟨D,hDB,hG,hdB,hd,hCone,hGeo,hK4Scalar⟩ :=
    H₂ c hc uIn ⟨hu₂,hu.2⟩ eps ⟨he.1,lt_min he₂' heIn⟩
  obtain ⟨Dlapse,_,hGlapse,_,hdLapse,hConeLapse,hK4Lapse⟩ :=
    H₃ c hc uIn ⟨hu₃,hu.2⟩ eps ⟨he.1,lt_min he₃' heIn⟩
  change D.domainEps = G at hG
  change Dfirst.domainEps = G at hGfirst
  change Dlapse.domainEps = G at hGlapse
  let top := epsilonSeam c Λ eps
  have hEdge (v : ℝ) (hv : v ∈ Icc a top) : (a,v) ∈ G :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hConePos (v : ℝ) (hv : v ∈ Icc a top) : 0 < partialV G D.radiusEps (a,v) := by
    rw [← hG,D.dRadius_eq hv]
    exact D.dRadius_pos v hv
  have hSol : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps :=
    hG ▸ D.solutionEps
  have hSame {O R P : ℝ × ℝ → ℝ}
      (hS : IsDoubleNullSolution 3 Λ G O R P)
      (hD : HasCenterData G (phiCenterLog ce) O R P)
      (hTrace : ∀ v, (a,v) ∈ G →
        R (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        P (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) :
      EqOn O D.OmegaEpsSq G ∧ EqOn R D.radiusEps G ∧ EqOn P D.phiEps G := by
    have hh := r63b4_prescribedRegionI_eq hΛ ha hIn.le D.hab hS hSol hD hd
      (fun v hv => (hTrace v (hEdge v hv)).1.trans (hCone v (hEdge v hv)).1.symm)
      (fun v hv => (hTrace v (hEdge v hv)).2.trans (hCone v (hEdge v hv)).2.symm)
      hConePos
    exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  have hAnomalyJets (D' : NonCollapsingSolutionData a top eps Λ)
      (hG' : D'.domainEps = G) (hR : EqOn D'.radiusEps D.radiusEps G)
      {v : ℝ} (hv : v ∈ Icc a top) :
      partialV D'.domain D'.radius (a,v) = partialV D.domain D.radius (a,v) ∧
      partialV D'.domain (partialV D'.domain D'.radius) (a,v) =
        partialV D.domain (partialV D.domain D.radius) (a,v) := by
    have hFirst := D'.dRadius_eq hv
    have hSecond := coneRadiusSecondEq D' hv
    have hFirstD := D.dRadius_eq hv
    have hSecondD := coneRadiusSecondEq D hv
    rw [hG'] at hFirst hSecond
    rw [hG] at hFirstD hSecondD
    have hRV : EqOn (partialV G D'.radiusEps) (partialV G D.radiusEps) G :=
      fun _ hq => partialV_congr hR hq
    exact ⟨hFirst.symm.trans ((hRV (hEdge v hv)).trans hFirstD),
      hSecond.symm.trans ((partialV_congr hRV (hEdge v hv)).trans hSecondD)⟩
  have hTop (p : ℝ × ℝ) (hp : p ∈ G) : p.2 ≤ top :=
    ((r63b3_regionIEps_compactPast (uIn := uIn) (c := c) (Λ := Λ) (eps := eps) ha).2.1 hp).2.2.2
  have haFold : uEps eps = a := rfl
  have hGFold : regionIEps uIn a c Λ eps = G := rfl
  have hcFold : cEps c eps = ce := rfl
  refine ⟨D,hDB,hG,hdB,hd,hCone,?_,?_,⟨hGeo,hK4Scalar⟩,?_⟩
  · intro p hp hOff
    obtain ⟨_,hR,hP⟩ := hSame hs₀ hd₀ hCone₀
    have hF : EqOn (scalarForcing G r₀ ce) (scalarForcing G D.radiusEps ce) G := by
      intro q hq
      simp only [scalarForcing,hR hq,partialV_congr hR hq,partialU_congr hR hq]
    have hW : EqOn (weightedScalar r₀ φ₀ ce) (weightedScalar D.radiusEps D.phiEps ce) G := by
      intro q hq
      simp only [weightedScalar,hR hq,hP hq]
    have hPV : EqOn (partialV G (weightedScalar r₀ φ₀ ce))
        (partialV G (weightedScalar D.radiusEps D.phiEps ce)) G :=
      fun _ hq => partialV_congr hW hq
    have hError : EqOn (fun q => φ₀ q-GarfExact.phi ce q)
        (fun q => D.phiEps q-GarfExact.phi ce q) G :=
      fun _ hq => congrArg (fun x => x-GarfExact.phi ce _) (hP hq)
    have h := hK1 p hp hOff
    simp only [haFold,hGFold,hcFold] at h
    simpa only [hR hp,hP hp,hF hp,partialU_congr hPV hp,partialU_congr hW hp,hPV hp,
      partialU_congr hError hp,partialV_congr hError hp] using h
  · intro L h1 p hp
    obtain ⟨hO,hR,_⟩ := hSame (hGfirst ▸ Dfirst.solutionEps) hdFirst hConeFirst
    have hLog : EqOn (fun q => Real.log (Dfirst.OmegaEpsSq q))
        (fun q => Real.log (D.OmegaEpsSq q)) G :=
      fun _ hq => congrArg Real.log (hO hq)
    have hL : EqOn (logLapseError Dfirst.OmegaEpsSq ce) L G :=
      fun _ hq => by simp only [L,logLapseError,hO hq]
    have hRV : EqOn (partialV G Dfirst.radiusEps) (partialV G D.radiusEps) G :=
      fun _ hq => partialV_congr hR hq
    have hRU : EqOn (partialU G Dfirst.radiusEps) (partialU G D.radiusEps) G :=
      fun _ hq => partialU_congr hR hq
    have hRVV : EqOn (partialV G (partialV G Dfirst.radiusEps))
        (partialV G (partialV G D.radiusEps)) G := fun _ hq => partialV_congr hRV hq
    have hRUU : EqOn (partialU G (partialU G Dfirst.radiusEps))
        (partialU G (partialU G D.radiusEps)) G := fun _ hq => partialU_congr hRU hq
    have h := hK23 p hp
    dsimp only at h ⊢
    simp only [haFold,hGFold,hcFold] at h
    by_cases hh : a < p.2
    · obtain ⟨hj₁,hj₂⟩ := hAnomalyJets Dfirst hGfirst hR ⟨hh.le,hTop p hp⟩
      simpa only [hh,ite_true,hj₁,hj₂,partialU_congr hL hp,partialV_congr hL hp,
        partialV_congr hLog hp,partialV_congr hO hp,partialU_congr hRVV hp,
        partialV_congr hRUU hp,hRVV hp,hRUU hp,hR hp] using h
    · simpa only [hh,ite_false,partialU_congr hL hp,partialV_congr hL hp,
        partialV_congr hLog hp,partialV_congr hO hp,partialU_congr hRVV hp,
        partialV_congr hRUU hp,hRVV hp,hRUU hp,hR hp] using h
  · intro L h1 H p hp
    obtain ⟨hO,hR,_⟩ := hSame (hGlapse ▸ Dlapse.solutionEps) hdLapse hConeLapse
    have hL : EqOn (logLapseError Dlapse.OmegaEpsSq ce) L G :=
      fun _ hq => by simp only [L,logLapseError,hO hq]
    have h := hK4Lapse p hp
    dsimp only at h ⊢
    simp only [haFold,hGFold,hcFold] at h
    by_cases hh : a < p.2
    · obtain ⟨hj₁,hj₂⟩ := hAnomalyJets Dlapse hGlapse hR ⟨hh.le,hTop p hp⟩
      simpa only [h1,H,hh,ite_true,hj₁,hj₂,partialV_congr hL hp,hR hp,hO hp] using h
    · simpa only [H,hh,ite_false,partialV_congr hL hp,hR hp,hO hp] using h

end CriticalCollapse.Prio7
