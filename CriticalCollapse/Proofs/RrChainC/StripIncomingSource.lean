module

public import CriticalCollapse.Proofs.RrChainC.StripSeamBounds
public import CriticalCollapse.Proofs.RrChainC.StripSourceWidth
public import CriticalCollapse.Proofs.RrChainA.ApproximateEstimates

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData Rrx294 GammaCe RrChainA

/-- STRIP2-B (STRIP2-CLOSE §§2.2 and 2.7(d)). On a covered incoming
edge, the first-strip rows give the physical second-strip seam estimates.
In particular the same first-strip gamma row controls the outgoing seed
at the corner by the actual overlap equality. The coefficient and cutoff
are fixed before epsilon and all data. -/
theorem strip2B_incomingSource {n : ℕ} (hn : 4 ≤ n) {Λ A : ℝ}
    (hΛ : Λ < 0) (hA : 1 ≤ A) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let rho := (6*x-x^2)/4
    ∃ U > 0, U ≤ 1 ∧ ∃ C > 0,
      ∀ {c eps uIn V0 : ℝ}, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ 1/16 → -U ≤ uIn → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let T := uEps eps
      let v := epsilonSeam c Λ eps
      let V := epsilonVSeam n c Λ eps
      let b := (cEps c eps)^2
      let F := firstStrip c Λ uIn eps
      let gEnd := fun w => E.OmegaEpsSq (T,w) / partialV E.domainEps E.radiusEps (T,w)
      F ⊆ D.domainEps →
      IsDoubleNullSolution 3 Λ F D.OmegaEpsSq D.radiusEps D.phiEps →
      (∀ p ∈ F,
        |D.radiusEps p-|p.1|/2| ≤ A*|p.1|^(b+2) ∧
        |partialU F D.radiusEps p+1/2| ≤ A*|p.1|^2 ∧
        abs (partialU F D.phiEps p-cEps c eps/|p.1|) ≤ A*|p.1|^(1-alphaEps c eps) ∧
        |(D.OmegaEpsSq p/partialV F D.radiusEps p)/gammaA (cEps c eps) Λ p-1| ≤
          A*|p.1|^(2-alphaEps c eps)) →
      ∀ {S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      (∀ u ∈ Icc uIn T,
        r (u,V) = D.radiusEps (u,v) ∧
        partialU S r (u,V) = partialU F D.radiusEps (u,v) ∧
        partialU S φ (u,V) = partialU F D.phiEps (u,v) ∧
        Ω (u,V)/partialV S r (u,V) = D.OmegaEpsSq (u,v)/partialV F D.radiusEps (u,v)) →
      (∀ u ∈ Icc uIn T, 0 < Ω (u,V)/partialV S r (u,V)) →
      ∀ u ∈ Icc uIn T, |partialU S φ (u,V)| ≤ C*|u|^(-1 : ℝ) ∧
        |r (u,V)-|u|/2| ≤ C*|u|^(a+2) ∧ |partialU S r (u,V)+1/2| ≤ C*|u|^2 ∧
        |Real.log ((Ω (u,V)/partialV S r (u,V))/stripGammaA Λ b T gEnd (u,V))| ≤ C*|u|^rho := by
  intro x a rho
  obtain ⟨U,hU,hU1,C,hC,H⟩ := strip2B_seamBounds hn hΛ hA
  refine ⟨U,hU,hU1,C,hC,?_⟩
  intro c eps uIn V0 hc he he16 huIn hEnd hV0 D E T v V b F gEnd hSub hSol hRows S Ω r φ hTrace hPos u hu
  have hpar := rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hpar.1 hpar.2 he.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hshift.2.2.2.1])
  have hV := (rrP_actualVSeamUnit D E he).1
  have hVmem : V ∈ Icc V V0 := ⟨le_rfl,hV.le.trans hV0⟩
  have hG : 0 < gEnd V := by
    dsimp only [gEnd]
    rw [E.dRadius_eq hVmem]
    exact div_pos (E.solutionEps.2.2.2.2.2.1 _ (E.coneEps V hVmem)) (E.dRadius_pos V hVmem)
  have hp := strip2Z0_incomingInFirstStrip hΛ hce he hu
  have hCorner := strip2Z0_incomingInFirstStrip hΛ hce he (show T ∈ Icc uIn T from ⟨hEnd,le_rfl⟩)
  have hDerivative : partialV F D.radiusEps (T,v) = partialV D.domainEps D.radiusEps (T,v) :=
    Model2.partialV_subset hSub hSol.2.1 hCorner
      (D.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (hSub hCorner))
  have hSeed : gEnd V = D.OmegaEpsSq (T,v)/partialV F D.radiusEps (T,v) :=
    E.gamma_overlap.2.trans (congrArg (D.OmegaEpsSq (T,v) / ·) hDerivative.symm)
  obtain ⟨hR,hRU,hPU,hγ⟩ := hTrace u hu
  obtain ⟨h1,h2,h3,h4⟩ := hRows _ hp
  have h4' := (hRows _ hCorner).2.2.2
  rw [← hR] at h1
  rw [← hRU] at h2
  rw [← hPU] at h3
  rw [← hγ] at h4
  rw [← hSeed] at h4'
  have hh := H hc he he16 (huIn.trans hu.1) hu.2 (hPos u hu) hG h1 h2 h3 h4 h4'
  obtain ⟨ha,_,hρ,_,_⟩ := strip2B_sourceExponents (eta := 0) hn hc
  change c^2 = a at ha
  have hρ' : 2-((2*(n : ℝ)-1)/(2*(n : ℝ)))*((2*(n : ℝ)-1)/(2*(n : ℝ))+1) = rho := by
    rw [← hc]
    simpa only [sub_zero] using hρ.symm
  rw [hρ'] at hh
  rw [hc.symm.trans ha] at hh
  exact hh

end CriticalCollapse.RrChainC
