module

public import CriticalCollapse.Proofs.Ria279.ScalarFirst
public import CriticalCollapse.Proofs.Ria279.LapseRadius
public import CriticalCollapse.Proofs.Ria279.ImprovedAll
public import CriticalCollapse.Proofs.Ria279.C2Parent
public import CriticalCollapse.Proofs.Ria279.LapseParentFive
public import CriticalCollapse.Proofs.Ria279.C3ParentFive
public import CriticalCollapse.Proofs.Ria279.C3PhiParentSix
public import CriticalCollapse.Proofs.Ria279.C3LapseParentFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull

/-- Graph node P:main-proposition-region-i (arXiv v1 L.1184–1270): all the
quantitative C0–C3 pointwise clauses, with one common positive coefficient
and one cutoff, fixed before initial time and the centre-data solution.
The lapse error is the literal difference of the two logarithms. -/
theorem mainPropositionRegionI_pointwise7 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ C > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    let f := fun q => φ q-garfinklePhi c q
    let δ := 1+alphaC c/(2*c^2)-alphaC c
    let L := fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q)
    let lΩ := fun q => Real.log (Ω q)
    let lΩG := fun q => Real.log (garfinkleOmega2 c q)
    ∀ p ∈ D,
      |f p| ≤ C*r p*|p.1|^δ ∧
      |partialU D f p| ≤ C*|p.1|^δ ∧
      |partialV D f p| ≤ C*(|p.1|^(c^2+1)*|p.2|^(-(c^2))+|p.1|^δ) ∧
      |partialV D L p| ≤ C*|p.1|^(δ+1/2)*|p.2|^(-(1:ℝ)/2) ∧
      |partialU D L p| ≤ C*|p.1|^δ ∧
      |partialV D Ω p| ≤ C*|p.1|^(c^2)*|p.2|^(-(c^2)-1) ∧
      |partialU D (partialV D (partialV D r)) p| ≤ C*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialU D (partialU D (partialV D r)) p| ≤ C*(|p.1|/|p.2|)^(c^2) ∧
      |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialU D (partialU D r) p| ≤ C*|p.1| ∧
      |f p| ≤ C*min ((r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialU D f p| ≤ C*min ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        (r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialV D f p| ≤ C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialU D (partialV D f) p| ≤ C*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialV D L p| ≤ C*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) ∧
      |Ω p-garfinkleOmega2 c p| ≤ C*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) ∧
      |partialV D (partialV D f) p| ≤ C*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialU D (partialV D (partialV D f)) p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialU D (partialV D (partialV D lΩ)) p-partialU D (partialV D (partialV D lΩG)) p| ≤
        C*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialV D (partialV D lΩ) p-partialV D (partialV D lΩG) p+Λ/2| ≤
        C*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialV D (partialV D Ω) p-partialV D (partialV D (garfinkleOmega2 c)) p| ≤
        C*(|p.1|/|p.2|)^(2*c^2+3/2) ∧
      |partialV D (partialV D (partialV D r)) p| ≤
      C*|p.1|^(c^2+2)*|p.2|^(-c^2-2) ∧
      |partialU D (partialV D (partialV D (partialV D
        (fun q => Real.sqrt (r q)*(φ q-garfinklePhi c q))))) p| ≤
        C*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2) ∧
      |partialV D (partialV D (partialV D (fun q => φ q-garfinklePhi c q))) p| ≤
        C*|p.1|^(c^2+1)*|p.2|^(-c^2-2) ∧
      |partialV D (partialV D (partialV D lΩ)) p-partialV D (partialV D (partialV D lΩG)) p| ≤
        C*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := by
  obtain ⟨Q1,hQ1,U1,hU1,H1⟩ := mainPropositionRegionI_c1_phiEstimates c Λ hΛ hc hc1
  obtain ⟨Q2,hQ2,U2,hU2,H2⟩ := mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc hc1
  obtain ⟨Q3,hQ3,U3,hU3,H3⟩ := mainPropositionRegionI_c1_improvedRWeights c Λ hΛ hc hc1
  obtain ⟨Q4,hQ4,U4,hU4,H4⟩ := mainPropositionRegionI_c2_phiEstimates c Λ hΛ hc hc1
  obtain ⟨Q5,hQ5,U5,hU5,H5⟩ := mainPropositionRegionI_c2_lapseEstimates5 c Λ hΛ hc hc1
  obtain ⟨Q6,hQ6,U6,hU6,H6⟩ := mainPropositionRegionI_c3_rBound5 c Λ hΛ hc hc1
  obtain ⟨Q7,hQ7,U7,hU7,H7⟩ := mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hc hc1
  obtain ⟨Q8,hQ8,U8,hU8,H8⟩ := mainPropositionRegionI_c3_lapseEstimates5 c Λ hΛ hc hc1
  let C := Q1+Q2+Q3+Q4+Q5+Q6+Q7+Q8
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCQ1 : Q1 ≤ C := by dsimp only [C]; linarith only [hQ1,hQ2,hQ3,hQ4,hQ5,hQ6,hQ7,hQ8]
  have hCQ2 : Q2 ≤ C := by dsimp only [C]; linarith only [hQ1,hQ2,hQ3,hQ4,hQ5,hQ6,hQ7,hQ8]
  have hCQ3 : Q3 ≤ C := by dsimp only [C]; linarith only [hQ1,hQ2,hQ3,hQ4,hQ5,hQ6,hQ7,hQ8]
  have hCQ4 : Q4 ≤ C := by dsimp only [C]; linarith only [hQ1,hQ2,hQ3,hQ4,hQ5,hQ6,hQ7,hQ8]
  have hCQ5 : Q5 ≤ C := by dsimp only [C]; linarith only [hQ1,hQ2,hQ3,hQ4,hQ5,hQ6,hQ7,hQ8]
  have hCQ6 : Q6 ≤ C := by dsimp only [C]; linarith only [hQ1,hQ2,hQ3,hQ4,hQ5,hQ6,hQ7,hQ8]
  have hCQ7 : Q7 ≤ C := by dsimp only [C]; linarith only [hQ1,hQ2,hQ3,hQ4,hQ5,hQ6,hQ7,hQ8]
  have hCQ8 : Q8 ≤ C := by dsimp only [C]; linarith only [hQ1,hQ2,hQ3,hQ4,hQ5,hQ6,hQ7,hQ8]
  let U := min U1 (min U2 (min U3 (min U4 (min U5 (min U6 (min U7 (U8)))))))
  have hU : 0 < U := by dsimp only [U]; positivity
  refine ⟨C,hC,U,hU,?_⟩
  intro uIn huIn D Ω r φ hs hdata f δ L lΩ lΩG p hp
  have hUU1 : U ≤ U1 := (min_le_left _ _)
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith only [huIn.1,hUU1],huIn.2⟩
  have h1 := H1 uIn hu1 Ω r φ hs hdata p hp
  have hUU2 : U ≤ U2 := (min_le_right _ _).trans ((min_le_left _ _))
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith only [huIn.1,hUU2],huIn.2⟩
  have h2 := H2 uIn hu2 Ω r φ hs hdata p hp
  have hUU3 : U ≤ U3 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _)))
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith only [huIn.1,hUU3],huIn.2⟩
  have h3 := H3 uIn hu3 Ω r φ hs hdata p hp
  have hUU4 : U ≤ U4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _))))
  have hu4 : uIn ∈ Ico (-U4) 0 := ⟨by linarith only [huIn.1,hUU4],huIn.2⟩
  have h4 := H4 uIn hu4 Ω r φ hs hdata p hp
  have hUU5 : U ≤ U5 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _)))))
  have hu5 : uIn ∈ Ico (-U5) 0 := ⟨by linarith only [huIn.1,hUU5],huIn.2⟩
  have h5 := H5 uIn hu5 Ω r φ hs hdata p hp
  have hUU6 : U ≤ U6 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _))))))
  have hu6 : uIn ∈ Ico (-U6) 0 := ⟨by linarith only [huIn.1,hUU6],huIn.2⟩
  have h6 := H6 uIn hu6 Ω r φ hs hdata p hp
  have hUU7 : U ≤ U7 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _)))))))
  have hu7 : uIn ∈ Ico (-U7) 0 := ⟨by linarith only [huIn.1,hUU7],huIn.2⟩
  have h7 := H7 uIn hu7 Ω r φ hs hdata p hp
  have hUU8 : U ≤ U8 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _)))))))
  have hu8 : uIn ∈ Ico (-U8) 0 := ⟨by linarith only [huIn.1,hUU8],huIn.2⟩
  have h8 := H8 uIn hu8 Ω r φ hs hdata p hp
  have hr : 0 ≤ r p := (hdata.1 p hp).1
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (h1.1).trans (by gcongr)
  · exact (h1.2.2.2.1).trans (by gcongr)
  · exact (h1.2.2.2.2).trans (by gcongr)
  · exact (h2.1).trans (by gcongr)
  · exact (h2.2.1).trans (by gcongr)
  · exact (h2.2.2.1).trans (by gcongr)
  · exact (h2.2.2.2.1).trans (by gcongr)
  · exact (h2.2.2.2.2.1).trans (by gcongr)
  · exact (h2.2.2.2.2.2.1).trans (by gcongr)
  · exact (h2.2.2.2.2.2.2).trans (by gcongr)
  · exact (h3.1).trans (by gcongr)
  · exact (h3.2.1).trans (by gcongr)
  · exact (h3.2.2.1).trans (by gcongr)
  · exact (h3.2.2.2.1).trans (by gcongr)
  · exact (h3.2.2.2.2.1).trans (by gcongr)
  · exact (h3.2.2.2.2.2.1).trans (by gcongr)
  · exact (h4.2.2.1).trans (by gcongr)
  · exact (h4.2.2.2).trans (by gcongr)
  · exact (h5.1).trans (by gcongr)
  · exact (h5.2.2.1).trans (by gcongr)
  · exact (h5.2.2.2).trans (by gcongr)
  · exact (h6).trans (by gcongr)
  · exact (h7.1).trans (by gcongr)
  · exact (h7.2).trans (by gcongr)
  · exact (h8.2.2).trans (by gcongr)

end CriticalCollapse.Ria279
