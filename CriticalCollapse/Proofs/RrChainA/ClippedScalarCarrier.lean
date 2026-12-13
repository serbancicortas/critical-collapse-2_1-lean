module

public import CriticalCollapse.Proofs.RrChainA.ClippedMixedData
public import CriticalCollapse.Proofs.RrChainA.ClippedScalarFirstDerivative

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GammaCe GarfExact NCData Elem Ri211 MiscBGB

/-- R63B-4 K1e (RR-63B-STEPS L204): the source background and the
prescribed traces yield a cone carrier for the given Region I solution.
Its epsilon domain and fields are those of that same solution. -/
theorem r63b4_sourceConeCarrier {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
    let a := uEps eps
    let top := vCurveEps c Λ eps a
    let G := regionIEps uIn a c Λ eps
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ G Ω r φ →
      HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
      (∀ v, (a,v) ∈ G → r (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) →
      ∃ D : NonCollapsingSolutionData a top eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
        D.OmegaEpsSq = Ω ∧ D.radiusEps = r ∧ D.phiEps = φ ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi := by
  obtain ⟨U,hU,e,he,hecap,H⟩ := r63b3_sourceMixedData hn hΛ
  refine ⟨U,hU,e,he,hecap,?_⟩
  intro c hc uIn hu hcut eps heps he' hIn a top G Ω r φ hs hd htrace
  obtain ⟨_,ΩB,rB,φB,_,hB,hdB,hCone,_,hrB,hφB,_,eta,heta,_,_,_,hMixed⟩ :=
    H c hc uIn hu hcut eps heps he' hIn
  have htop : a < top := (lt_add_of_pos_right _ heta).trans_le hMixed.eta_right
  have hEdge (v : ℝ) (hv : v ∈ Icc a top) : (a,v) ∈ G :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hcenter : a ∈ Icc a top := ⟨le_rfl,htop.le⟩
  have hVertex := hdB.2 _ (hCone a hcenter).1 rfl
  let D : NonCollapsingSolutionData a top eps Λ := {
    domain := regionK (c^2) (curveCoeffEps c Λ 0) uIn
    domainEps := G
    OmegaSq := ΩB
    OmegaEpsSq := Ω
    radius := rB
    radiusEps := r
    phi := φB
    phiEps := φ
    hab := htop
    solution := hB 3 (by norm_num)
    solutionEps := hs
    cone := fun v hv => (hCone v hv).1
    coneEps := hEdge
    radius_data := fun v hv => (htrace v (hEdge v hv)).1.trans (hrB (hCone v hv).1).symm
    scalar_data := fun v hv => (htrace v (hEdge v hv)).2.trans
      (congrArg (fun x => (1-eps)*x) (hφB (hCone v hv).1).symm)
    dRadius_pos := fun v hv => (hCone v hv).2.1
    Omega_vertex := hVertex.2.2.2.2.1
    OmegaEps_vertex := (hd.2 _ (hEdge a hcenter) rfl).2.2.2.2.1
    dRadius_vertex := hVertex.1
  }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,hdB⟩

end CriticalCollapse.RrChainA
