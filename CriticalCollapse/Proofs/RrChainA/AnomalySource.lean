module

public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.RrChainA.AnomalyPhysicalSeam

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology GarfExact Ri211 NCData Rrx294 GammaCe Elem MiscBGB

/-- Graph node RR-F1-H (RR-F1-DOWNSTREAM L7–26): the anomaly and
its two signed derivatives on the actual prescribed cone satisfy
the upper, lower and corner bounds. The actual solution gives the
continuity of the physical second lapse jet across the seam. -/
theorem rrF1H_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ b > 0, ∃ U > 0, U ≤ 1 ∧
    ∃ epsRR > 0, epsRR ≤ 1/16 ∧ epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < epsRR → uIn < uEps eps →
    let R := regionIEps uIn (uEps eps) c Λ eps
    ∃ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
      D.domainEps = R ∧
      EqOn D.OmegaSq (bgSourceLapse hn hΛ uIn) D.domain ∧
      EqOn D.radius (bgSourceRadius hn hΛ uIn) D.domain ∧
      EqOn D.phi (fun p => (c/b0c n)*bgSourceScalar hn hΛ uIn p) D.domain ∧
      let a := uEps eps
      let I := Icc a (epsilonSeam c Λ eps)
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h2 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))^2)
      (∀ v ∈ I,
        Real.log (D.OmegaEpsSq (a,v))-Real.log (garfinkleGamma ((1-eps)*c) (a,v)/2) =
          (1-eps)^2*(Real.log (D.OmegaSq (a,v))-Real.log (garfinkleGamma c (a,v)/2))+H v ∧
        HasDerivWithinAt H (h1 v) I v ∧ HasDerivWithinAt h1 (h2 v) I v ∧
        |H v| ≤ C*eps*|a|^(2-c^2*(c^2+1)) ∧
        |h1 v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-1) ∧
        |h2 v| ≤ C*eps*|a|^(c^2+2)*|v|^(-c^2-2) ∧
        (|v| ≤ |a|/4 →
          0 < b*eps*|Λ| *|a|^(c^2+2)*|v|^(-c^2-1) ∧
          b*eps*|Λ| *|a|^(c^2+2)*|v|^(-c^2-1) ≤ h1 v)) ∧
      H a = 0 ∧ h1 a = 0 ∧ h2 a = eps*(2-eps)*|Λ|/2 ∧
      Tendsto h1 (𝓝[>] a) (𝓝 0) ∧ Tendsto h2 (𝓝[>] a) (𝓝 (eps*(2-eps)*|Λ|/2)) ∧
      (∀ u, uIn ≤ u → u < a → a < vCurveEps c Λ eps u →
        ContinuousAt (fun v => partialV D.domainEps (partialV D.domainEps
          (fun q => Real.log (D.OmegaEpsSq q)-Real.log (garfinkleGamma (cEps c eps) q/2))) (u,v)) a) := by
  obtain ⟨C,hC,b,hb,UH,hUH,hUH1,HH⟩ := rrF1H_onPrescribedCone hn hΛ
  obtain ⟨UB,hUB,eB,heB,_,HB⟩ := r63b1_source hn hΛ
  obtain ⟨_,_,UR,hUR,eR,heR,heRcap,HR⟩ := r63b3_source hn hΛ
  let U := min UH (min UB UR)
  let e := min (1/16) (min eB eR)
  refine ⟨C,hC,b,hb,U,lt_min hUH (lt_min hUB hUR),(min_le_left _ _).trans hUH1,
    e,lt_min (by norm_num) (lt_min heB heR),min_le_left _ _,
    ((min_le_right _ _).trans (min_le_right _ _)).trans heRcap,?_⟩
  intro c hc uIn huIn hu eps heps he hIn R
  have hUB' : |uIn| ≤ UB := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUR' : |uIn| ≤ UR := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  have heε : eps < min eB eR := he.trans_le (min_le_right _ _)
  have he16 : eps ≤ 1/16 := he.le.trans (min_le_left _ _)
  obtain ⟨B,hDom,hBg,hΩB,hrB,hφB,_⟩ :=
    HB c hc uIn huIn hUB' eps heps (heε.trans_le (min_le_left _ _)) hIn
  obtain ⟨Ω,r,φ,hs,hd,hCone,_⟩ :=
    HR c hc uIn huIn hUR' eps heps (heε.trans_le (min_le_right _ _)) hIn
  let a := uEps eps
  let top := epsilonSeam c Λ eps
  have hR (v : ℝ) (hv : v ∈ Icc a top) : (a,v) ∈ R :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  let D : NonCollapsingSolutionData a top eps Λ := { B with
    domainEps := R
    OmegaEpsSq := Ω
    radiusEps := r
    phiEps := φ
    solutionEps := hs
    coneEps := hR
    radius_data := fun v hv => (hCone v (hR v hv)).1.trans (hrB (B.cone v hv)).symm
    scalar_data := fun v hv => (hCone v (hR v hv)).2.trans
      (congrArg (fun x => (1-eps)*x) (hφB (B.cone v hv)).symm)
    OmegaEps_vertex := (hd.2 _ (hR a ⟨le_rfl,B.hab.le⟩) rfl).2.2.2.2.1
  }
  refine ⟨D,hDom,rfl,hΩB,hrB,hφB,?_⟩
  have hH := HH c uIn eps hc huIn (hu.trans (min_le_left _ _)) heps he16 D hDom hBg
  refine ⟨hH.1,hH.2.1,hH.2.2.1,hH.2.2.2.1,hH.2.2.2.2.1,hH.2.2.2.2.2,?_⟩
  intro u hu0 hua hcurve
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4)
      (rrP_parameterShifts hc0 hc1 heps.le he16).2.2.2.1.le)
  exact rrF1H_physicalSecondJetContinuous hΛ hce (uEps_neg heps) hu0 hua hcurve hs

end CriticalCollapse.RrChainA
