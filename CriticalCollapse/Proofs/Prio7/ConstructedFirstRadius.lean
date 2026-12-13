module

public import CriticalCollapse.Proofs.Prio7.FirstLapseWithRadius
public import CriticalCollapse.Proofs.Prio7.SourceFirstRadius

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact NCData Elem Ri211 Rrx294 GammaCe MiscBGB Rij276

/-- R63B-4 K2a–K2c and K3a–K3c (RR-63B-STEPS §5.2).
The signed first lapse estimates and all four differentiated radius
estimates hold on the same prescribed development over the original
epsilon range. -/
theorem r63b4_constructedFirstRadiusAndLapse {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n:ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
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
        let r := D.radiusEps
        let X := |p.1|/|p.2|
        |partialU G L p| ≤ B*|p.1|^δ ∧
        |partialV G L p-(if a < p.2 then h1 p.2 else 0)| ≤ B*(|p.1|^δ*Real.sqrt X) ∧
        |partialV G L p| ≤ B*(|p.1|^δ*Real.sqrt X)+(if a < p.2 then |h1 p.2| else 0) ∧
        |partialV G (fun q => Real.log (D.OmegaEpsSq q)) p| ≤ B/|p.2| ∧
        |partialV G D.OmegaEpsSq p| ≤ B*X^(ce^2)/|p.2| ∧
        |partialU G (partialV G (partialV G r)) p| ≤ C*X^(ce^2+1) ∧
        |partialV G (partialU G (partialU G r)) p| ≤ C*X^(ce^2) ∧
        |partialV G (partialV G r) p| ≤ C*r p*X^(ce^2+1) ∧
        |partialU G (partialU G r) p| ≤ C*|p.1| := by
  obtain ⟨B,hB,U₁,hU₁,e₁,he₁,heCap,H⟩ := r63b4_firstLapseWithRadius hn hΛ
  obtain ⟨C,hC,U₂,hU₂,e₂,he₂,_,HR⟩ := r63b4_firstRadiusFromLapse hn hΛ hB.le hB.le
  let U := min (min U₁ U₂) (1/2)
  let e := min e₁ e₂
  refine ⟨B,hB,C,hC,U,lt_min (lt_min hU₁ hU₂) (by norm_num),e,lt_min he₁ he₂,
    (min_le_left e₁ e₂).trans heCap,?_⟩
  intro c hc uIn hu eps he a G ce δ
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hu₁ := huAbs.trans ((min_le_left _ _).trans (min_le_left U₁ U₂))
  have hu₂ : uIn ∈ Ico (-U₂) (0:ℝ) := by
    have hh : U ≤ U₂ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨(neg_le_neg hh).trans hu.1,hu.2⟩
  have hu1 : -1 < uIn := by
    have hh := huAbs.trans (min_le_right _ _)
    rw [abs_of_neg hu.2] at hh
    linarith only [hh]
  have heps1 := he.2.trans_le (min_le_right e (eps1 uIn))
  have hIn := ((bn01_between_iff hu.2 hu1 he.1).2 heps1).1
  have he₁' := he.2.trans_le ((min_le_left e (eps1 uIn)).trans (min_le_left e₁ e₂))
  have he₂' := he.2.trans_le ((min_le_left e (eps1 uIn)).trans (min_le_right e₁ e₂))
  obtain ⟨D,hDB,hDE,hdB,hdE,hCone,hLow,hLapse⟩ := H c hc uIn hu.2 hu₁ eps he.1 he₁' hIn
  have hRad := HR c hc uIn hu₂ eps ⟨he.1,lt_min he₂' heps1⟩ D hDB hDE hdB hdE (by
    intro p hp
    obtain ⟨hu',hRlo,hRhi,hRV,hRU,hΩ⟩ := hLow p hp
    exact ⟨hu',hRlo,hRhi,hRV,hRU,hΩ,(hLapse p hp).2.2.2.2,(hLapse p hp).1⟩)
  refine ⟨D,hDB,hDE,hdB,hdE,hCone,?_⟩
  intro L h1 p hp r X
  obtain ⟨hU,hSigned,hV,hCrudeLog,hCrude⟩ := hLapse p hp
  exact ⟨hU,hSigned,hV,hCrudeLog,hCrude,hRad p hp⟩

end CriticalCollapse.Prio7
