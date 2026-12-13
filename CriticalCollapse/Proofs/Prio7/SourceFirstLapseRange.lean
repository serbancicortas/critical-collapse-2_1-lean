module

public import CriticalCollapse.Proofs.RrChainA.FirstLapseFullSource

@[expose] public section
namespace CriticalCollapse.Prio7
open Set GarfExact NCData Elem Ri211 Ria279 Rij276 Rrx294 MiscBGB GammaCe RiEps

/-- R63B-4 K2a–K2c and the signed first lapse row of RR-F1-L1,
on one prescribed development. The first anomaly is present only above
the seam. These bounds hold throughout the original cone and epsilon ranges. -/
theorem r63b4_firstLapseOnSourceRange {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    let δ := (1-ce^2)*(3+2*ce^2)/2
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
      D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      let L := logLapseError D.OmegaEpsSq ce
      let h1 := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      ∀ p ∈ G,
        |partialU G L p| ≤ B*|p.1|^δ ∧
        |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤
          B*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) ∧
        |partialV G L p| ≤ B*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|))+
          (if a < p.2 then |h1 p.2| else 0) ∧
        |partialV G (fun q => Real.log (D.OmegaEpsSq q)) p| ≤ B/|p.2| ∧
        |partialV G D.OmegaEpsSq p| ≤ B*(|p.1|/|p.2|)^(ce^2)/|p.2| := by
  obtain ⟨B,hB,U,hU,e,he,heCap,H⟩ := RrChainA.r63b4_firstLapse_source hn hΛ
  refine ⟨B,hB,min U (1/2),lt_min hU (by norm_num),e,he,heCap,?_⟩
  intro c hc uIn hu eps heps
  have huU : |uIn| ≤ min U (1/2) := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1]
  have hu1 : -1 < uIn := by
    have hhalf := huU.trans (min_le_right U (1/2))
    rw [abs_of_neg hu.2] at hhalf
    linarith only [hhalf]
  have hIn := ((bn01_between_iff hu.2 hu1 heps.1).2
    (heps.2.trans_le (min_le_right e _))).1
  exact H c hc uIn hu.2 (huU.trans (min_le_left _ _)) eps heps.1
    (heps.2.trans_le (min_le_left e _)) hIn

end CriticalCollapse.Prio7
