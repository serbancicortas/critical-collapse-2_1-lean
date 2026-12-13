module

public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.RrChainA.PrescribedRegionIUniqueness

@[expose] public section
namespace CriticalCollapse.Prio7
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Rrx294 GammaCe MiscBGB Rij276 RrChainA

/-- R63B-3 (RR-63B-STEPS L127–174). The complete clipped bootstrap
rows hold for the prescribed development. Its equality to the
constructed solution follows from the centre and cone traces. -/
theorem r63b3_rowsOnPrescribedDevelopment {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
      let G := regionIEps uIn (uEps eps) c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
      D.domainEps = G →
      let Ω := D.OmegaEpsSq
      let r := D.radiusEps
      let φ := D.phiEps
      let f := fun q => φ q - GarfExact.phi ce q
      let δ := (1-ce^2)*(3+2*ce^2)/2
      let β := (2-alphaEps c eps)/2
      let γ := fun p => Ω p / partialV G r p
      let EΔ := fun p : ℝ × ℝ =>
        (∫ t in p.1..p.2, (partialV G f (p.1,t))^2) +
        ∫ s in p.1..min p.2 (uEps eps), (partialU G f (s,p.2))^2
      HasCenterData G (phiCenterLog ce) Ω r φ →
      (∀ v, (uEps eps,v) ∈ G →
        r (uEps eps,v) = bgSourceRadius hn hΛ uIn (uEps eps,v) ∧
        φ (uEps eps,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (uEps eps,v))) →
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
        Ω p = γ p*partialV G r p ∧
        Real.exp (-1)*gamma ce p ≤ γ p ∧ γ p ≤ Real.exp 1*gamma ce p ∧
        |Real.log (2*partialV G r p)| ≤ C*(gap^2*X^(ce^2)) ∧
        |Real.log (2*partialV G r p)| ≤ C*x^(2-alphaEps c eps) ∧
        |partialV G r p-1/2| ≤ C*(gap^2*X^(ce^2)) ∧
        |partialV G r p-1/2| ≤ C*x^(2-alphaEps c eps) ∧
        |partialU G r p+1/2| ≤ C*min (gap^2*X^(ce^2)) (gap*x) ∧
        |r p-gap/2| ≤ C*min (gap^3*X^(ce^2)) (gap^2*x) ∧
        EΔ p ≤ C*(gap*x^(2*δ)) ∧
        |Real.log (γ p) - Real.log (gamma ce p)| ≤ C*x^(2-alphaEps c eps) ∧
        C⁻¹*X^(ce^2) ≤ Ω p ∧ Ω p ≤ C*X^(ce^2) ∧
        C⁻¹*X^(ce^2) ≤ γ p ∧ γ p ≤ C*X^(ce^2) := by
  obtain ⟨C,hC,U,hU,e,he,heCap,H⟩ := r63b3_source hn hΛ
  refine ⟨C,hC,U,hU,e,he,heCap,?_⟩
  intro c hc uIn hu hCut eps heps heCut hIn G ce D hG Ω r φ f δ β γ EΔ hd hTrace p hp
  let a := uEps eps
  have ha := uEps_neg heps
  obtain ⟨O₀,r₀,φ₀,hs₀,hd₀,hTrace₀,H₀⟩ := H c hc uIn hu hCut eps heps heCut hIn
  have hSol : IsDoubleNullSolution 3 Λ G Ω r φ := hG ▸ D.solutionEps
  have hEdge (v : ℝ) (hv : v ∈ Icc a (epsilonSeam c Λ eps)) : (a,v) ∈ G :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hEq := r63b4_prescribedRegionI_eq hΛ ha hIn.le D.hab hs₀ hSol hd₀ hd
    (fun v hv => (hTrace₀ v (hEdge v hv)).1.trans (hTrace v (hEdge v hv)).1.symm)
    (fun v hv => (hTrace₀ v (hEdge v hv)).2.trans (hTrace v (hEdge v hv)).2.symm)
    (fun v hv => by
      change 0 < partialV G D.radiusEps (a,v)
      rw [← hG,D.dRadius_eq hv]
      exact D.dRadius_pos v hv)
  have hO : EqOn O₀ Ω G := fun q hq => (hEq q hq).1
  have hR : EqOn r₀ r G := fun q hq => (hEq q hq).2.1
  have hF : EqOn (fun q => φ₀ q-phi ce q) f G :=
    fun q hq => congrArg (fun x => x-phi ce q) (hEq q hq).2.2
  have hOut :
      (∫ t in p.1..p.2, (partialV G (fun q => φ₀ q-phi ce q) (p.1,t))^2) =
        ∫ t in p.1..p.2, (partialV G f (p.1,t))^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hp.2.2.1] at ht
    have hseg : (p.1,t) ∈ G := ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
    exact congrArg (fun x : ℝ => x^2) (partialV_congr hF hseg)
  have hIncoming :
      (∫ s in p.1..min p.2 a, (partialU G (fun q => φ₀ q-phi ce q) (s,p.2))^2) =
        ∫ s in p.1..min p.2 a, (partialU G f (s,p.2))^2 := by
    apply intervalIntegral.integral_congr
    intro s ht
    rw [uIcc_of_le (le_min hp.2.2.1 hp.2.1)] at ht
    have hseg := r63b3srcClipped_epsContainment7 ha hp
      (show (s,p.2) ∈ clippedDelta7 p.1 p.2 a from ⟨ht.1,ht.2,le_rfl⟩)
    exact congrArg (fun x : ℝ => x^2) (partialU_congr hF hseg)
  have h := H₀ p hp
  have hFold : regionIEps uIn a c Λ eps = G := rfl
  have haFold : uEps eps = a := rfl
  have hcFold : cEps c eps = ce := rfl
  simp only [haFold,hFold,hcFold] at h
  simpa only [hO hp,hR hp,partialU_congr hR hp,partialV_congr hR hp,hOut,hIncoming,γ,EΔ] using h

end CriticalCollapse.Prio7
