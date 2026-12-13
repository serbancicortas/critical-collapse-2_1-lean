module

public import CriticalCollapse.Proofs.RrChainD.ActualConeJetBounds
public import CriticalCollapse.Proofs.RrChainD.GLapseEdge

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem GammaCe Rrx294 RrChainB RrChainC DoubleNull

/-- STRIP2-CLOSE §§3.2–4.5 and STRIP2J-CLOSE §2.1. If the actual
development covers the closed source strip, its actual renormalized
solution has the source outgoing estimates with frozen within-strip
derivatives. All outgoing scalar, radius and lapse data through order
three are obtained from the actual background and Definition 6.1. -/
theorem strip2GJ_actualStripEdgeBounds (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ K ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ),
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → ∀ uIn ∈ Ico (-U) 0,
    ∀ eps ∈ Ioc (0 : ℝ) epsB, uIn < uEps eps → ∀ V0 : ℝ, 0 ≤ V0 →
    ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
      (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps) V0),
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
    HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.phi (uEps eps,V) = D.phi (Eiib299.chartW n (uEps eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
      E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
    strip2 uIn (uEps eps) (epsilonVSeam n c Λ eps) ⊆ E.domainEps →
    let a := c^2
    let m := (n : ℝ)
    let T := |uEps eps|
    let vE := epsilonVSeam n c Λ eps
    let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
    let w := tildeV eps a T γ
    let wE := w vE
    let fi := Function.invFunOn w (Icc vE 0)
    let Dw := strip2 uIn (uEps eps) wE
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a (fi p.2))
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    let Lw := fun p => Real.log (Ωw p)
    wE < 0 ∧ |wE| ≤ 1 ∧ |wE| ≤ K*T^((a+2)/(2*m)) ∧
    |wE|^(m/(a+2)) ≤ K*T^((1 : ℝ)/2) ∧
    IsDoubleNullSolution 3 Λ Dw Ωw rw φw ∧
    ∀ y ∈ Icc wE 0,
      let W := |y|
      |((partialV Dw)^[1] rw) (uEps eps,y)| ≤ C*(T^(a+2)+W^(2*m-1)) ∧
      |((partialV Dw)^[2] rw) (uEps eps,y)| ≤ C*(T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)) ∧
      |((partialV Dw)^[3] rw) (uEps eps,y)| ≤ C*(T^(3*a+4)+T^(a+2)*W^(m-2-m/(a+2))+W^(2*m-3)) ∧
      |((partialV Dw)^[1] φw) (uEps eps,y)| ≤ C*(T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)) ∧
      |((partialV Dw)^[2] φw) (uEps eps,y)| ≤ C*(T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)) ∧
      |((partialV Dw)^[3] φw) (uEps eps,y)| ≤
        C*(T^(3*a+3)+W^(m-3)*T^(-(1 : ℝ)/2)+W^(m-2-m/(a+2))*T^(a+1)) ∧
      |((partialV Dw)^[1] Lw) (uEps eps,y)| ≤ C*(T^(a+1)+W^(m-1-m/(a+2))) ∧
      |((partialV Dw)^[2] Lw) (uEps eps,y)| ≤ C*(T^(2*a+2)+W^(m-2-m/(a+2))) ∧
      |((partialV Dw)^[3] Lw) (uEps eps,y)| ≤ C*(T^(-(1/(4*m-2)))*
        (T^(3*a+3)+W^(m-2-m/(a+2))+W^(m-3)*T^(-(1 : ℝ)/2))) := by
  obtain ⟨U,hU,hU1,epsB,hepsB,hepsB1,K,hK,C,hC,H⟩ :=
    strip2GJ_actualConeJetBounds n hn Λ hΛ A hA
  refine ⟨U,hU,hU1,epsB,hepsB,hepsB1,K,hK,C,hC,?_⟩
  intro c hc uIn huIn eps heps hu V0 hV0 D E S hSol hData hCurve hRadius hScalar hLapse
    hCover a m T vE γ w wE fi Dw Ωw rw φw Lw
  let t := uEps eps
  let I := Icc vE V0
  let N := Icc vE 0
  let J := Icc wE 0
  have hVC : vE < 0 := (RrChainA.rrP_actualVSeamUnit D E heps.1).1
  have hsub : N ⊆ I := Icc_subset_Icc le_rfl hV0
  have hChart : IsIncrDiffeoOn 4 w fi N J := strip2G_actualChartC4 (a := a) E hVC hV0
  obtain ⟨hwNeg,hw1,hwWidth,hwPower,hRows⟩ := H c hc uIn huIn eps heps hu.le V0 hV0
    D E hSol hData hCurve hRadius hScalar hLapse
  have hChartSol := strip2G_actualChartSolution (a := a) E hu hVC hV0 hCover
  obtain ⟨rJet,fJet⟩ := strip2G_actualRadiusScalarEdgeJets (a := a) E hu hVC hV0 hCover
  have lJet := strip2G_actualLapseEdgeJets (a := a) E hu hVC hV0 hCover
  have hmap : ContDiffOn ℝ 3 (fun x : ℝ => (t,x)) I := by fun_prop
  have hJac := strip2G_actualLogJacobianC3 (a := a) E
  have hR3 : ContDiffOn ℝ 3 E.radiusEps E.domainEps :=
    E.solutionEps.2.2.2.1.of_le (by norm_num)
  have hR := hR3.comp hmap E.coneEps
  have hF := E.solutionEps.2.2.2.2.1.comp hmap E.coneEps
  refine ⟨hwNeg,hw1,hwWidth,hwPower,hChartSol.1,?_⟩
  intro y hy W
  let V := fi y
  have hV : V ∈ N := hChart.mapsTo_inv hy
  have hwV : w V = y := hChart.rightInvOn hy
  have rMatch (k : ℕ) (hk : k ≤ 3) :
      ((partialV Dw)^[k] rw) (t,y) =
        ((hatDerivative (coneLogJacobian E a) I)^[k] (fun x => E.radiusEps (t,x))) V := by
    rw [← hwV]
    exact (rJet k (by omega) V hV).trans (strip2G_hatJets_restrict hsub
      (uniqueDiffOn_Icc hVC) (uniqueDiffOn_Icc E.hVCV0) hJac hR hk hV)
  have fMatch (k : ℕ) (hk : k ≤ 3) :
      ((partialV Dw)^[k] φw) (t,y) =
        ((hatDerivative (coneLogJacobian E a) I)^[k] (fun x => E.phiEps (t,x))) V := by
    rw [← hwV]
    exact (fJet k hk V hV).trans (strip2G_hatJets_restrict hsub
      (uniqueDiffOn_Icc hVC) (uniqueDiffOn_Icc E.hVCV0) hJac hF hk hV)
  have lMatch (k : ℕ) (hk : k ≤ 3) :
      ((partialV Dw)^[k] Lw) (t,y) =
        ((hatDerivative (coneLogJacobian E a) I)^[k] (fun x =>
          Real.log (E.OmegaEpsSq (t,x)/(2*T^a/γ x)^(eps*(2-eps))))) V := by
    rw [← hwV]
    exact lJet k hk V hV
  rw [rMatch 1 (by norm_num),rMatch 2 (by norm_num),rMatch 3 (by norm_num),
    fMatch 1 (by norm_num),fMatch 2 (by norm_num),fMatch 3 (by norm_num),
    lMatch 1 (by norm_num),lMatch 2 (by norm_num),lMatch 3 (by norm_num)]
  have rows := hRows V hV
  dsimp only at rows
  have hwV' : tildeV eps (c^2) |uEps eps|
      (fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)) V = y := hwV
  rw [hwV'] at rows
  exact rows

end CriticalCollapse.RrChainD
