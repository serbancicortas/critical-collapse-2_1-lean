module

public import CriticalCollapse.Proofs.RrChainA.RegionITransportRows
public import CriticalCollapse.Proofs.RrChainA.FourthMixedClosed

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe RiEps

/-- R63B-4, the K1–K6 pointwise estimates on the prescribed epsilon
development, including the manuscript-order fourth mixed derivatives and
the corrected lapse terms. -/
theorem r63b4_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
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
        |partialU G (partialV G (partialV G (partialV G L))) p| ≤ C*X^(ce^2)/|p.2|^2 := by
  obtain ⟨CS,hCS,CL,hCL,C,hC,U,hU,e,he,hecap,H⟩ := r63b4_regionITransportRows hn hΛ
  refine ⟨CS,hCS,CL,hCL,C,hC,U,hU,e,he,hecap,?_⟩
  intro c hc uIn hu huCut eps heps heCut hi a G ce
  obtain ⟨D,hDB,hDG,hDBc,hd,hcone,hAnomaly,hScalar,hSigned,hGeometry⟩ :=
    H c hc uIn hu huCut eps heps heCut hi
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := heCut.le.trans (hecap.trans
    ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)])))
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ heps.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  refine ⟨D,hDB,hDG,hDBc,hd,hcone,hAnomaly,?_,hSigned,?_⟩
  · intro p hp
    rcases hScalar p hp with ⟨hValue,hForcing,hWeightedWave,hWeightedU,hWeightedV,hScalarU,hScalarV,
      hImprovedForcing,hEnergy,hImprovedValue,hImprovedU,hImprovedV,hMixedScalar,hForcingV,hMixedWeighted,
      hWeightedVV,hScalarVV,hScalarUVV,hForcingVV,hWaveOrder,hScalarVVV⟩
    exact ⟨hValue,hForcing,hWeightedWave,hWeightedU,hWeightedV,hScalarU,hScalarV,hImprovedForcing,hEnergy,
      hImprovedValue,hImprovedU,hImprovedV,hMixedScalar,hForcingV,hMixedWeighted,hWeightedVV,hScalarVV,
      hScalarUVV,hForcingVV,
      fun hOff => r63b4_fourthScalarClosed hΛ heps hce hi D hDG hd p hp hOff _ (hWaveOrder hOff),
      hScalarVVV⟩
  · intro p hp
    rcases hGeometry p hp with ⟨hLapseU,hLapseLower,hLapseUpper,hLogV,hLapseV,hRadiusUVV,hRadiusVUU,
      hRadiusVV,hRadiusUU,hLapseUVV,hLogVV,hLapseVV,hPhysicalVV,hRadiusVVV,hWaveOrder⟩
    exact ⟨hLapseU,hLapseLower,hLapseUpper,hLogV,hLapseV,hRadiusUVV,hRadiusVUU,hRadiusVV,hRadiusUU,
      hLapseUVV,hLogVV,hLapseVV,hPhysicalVV,hRadiusVVV,
      r63b4_fourthLapseClosed hΛ heps hce hi D hDG p hp _ hWaveOrder⟩

end CriticalCollapse.RrChainA
