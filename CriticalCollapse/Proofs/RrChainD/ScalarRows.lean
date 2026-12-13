module

public import CriticalCollapse.Proofs.RrChainD.CompanionWeighted

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): G1 and S1 with
one strictly positive coefficient and one cone threshold before all
fields and both cone scales. The analytic radius and two edge-data
inputs are retained; full source-predecessor instantiation is separate. -/
theorem strip2G_firstScalarRows {K B C a m : ℝ}
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m) :
    ∃ R > 0, R ≤ 1 ∧ ∃ C1 > 0,
    ∀ {Λ uIn uEnd wEnd : ℝ} {Ω r φ : ℝ × ℝ → ℝ},
      uIn < uEnd → uEnd < 0 → wEnd < 0 → |uIn| ≤ R →
      IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ →
      (∀ p ∈ strip2 uIn uEnd wEnd, 0 < r p) →
      |wEnd| ≤ K*|uEnd|^((a+2)/(2*m)) →
      (∀ p ∈ strip2 uIn uEnd wEnd, |p.1| ≤ B*r p) →
      (∀ p ∈ strip2 uIn uEnd wEnd, |partialU (strip2 uIn uEnd wEnd) r p| ≤ B) →
      (∀ p ∈ strip2 uIn uEnd wEnd,
        |partialV (strip2 uIn uEnd wEnd) r p| ≤ B*(|p.1|^(a+2)+|p.2|^(2*m-1))) →
      (∀ w ∈ Icc wEnd 0,
        |Real.sqrt (r (uEnd,w))*partialV (strip2 uIn uEnd wEnd) φ (uEnd,w)| ≤
          C*(|uEnd|^(a+(3 : ℝ)/2)+|w|^(m-1))) →
      (∀ u ∈ Icc uIn uEnd,
        |Real.sqrt (r (u,wEnd))*partialU (strip2 uIn uEnd wEnd) φ (u,wEnd)| ≤
          C*|u|^(-(1 : ℝ)/2)) →
      ∀ p ∈ strip2 uIn uEnd wEnd,
        |partialV (strip2 uIn uEnd wEnd) φ p| ≤
          C1*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C1*|p.1|^(-1 : ℝ) := by
  obtain ⟨R,hR,hR1,hG1⟩ := strip2G_scalarWeightedBound hK hB hC ha hm
  let F := C+B^2*C*(1+2*K^m)
  let CV := 2*F*Real.sqrt B
  let CU := (C+2*F*B^2*(K+K^m))*Real.sqrt B
  let C1 := max CV CU+1
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hCV : 0 ≤ CV := by dsimp [CV]; positivity
  have hC1 : 0 < C1 := by
    have H := hCV.trans (le_max_left CV CU)
    dsimp only [C1]
    linarith only [H]
  have hV : CV ≤ C1 := (le_max_left CV CU).trans (by dsimp only [C1]; linarith)
  have hU : CU ≤ C1 := (le_max_right CV CU).trans (by dsimp only [C1]; linarith)
  refine ⟨R,hR,hR1,C1,hC1,?_⟩
  intro Λ uIn uEnd wEnd Ω r φ hu hEnd hw hCone hsol hrpos hwidth hRadius hRu hRv hXdata hYdata
  have H := hG1 hu hEnd hw hCone hsol hrpos hwidth hRadius hRu hRv hXdata hYdata
  have HS := strip2G_scalarCompanionBound hu hEnd hw (hCone.trans hR1) hK hB hC
    (by positivity : 0 ≤ 2*F) ha hm hsol hrpos hwidth hRadius hRu hYdata
    (fun p hp => (H p hp).1)
  intro p hp
  exact ⟨((H p hp).2).trans (mul_le_mul_of_nonneg_right hV (by positivity)),
    (HS p hp).trans (mul_le_mul_of_nonneg_right hU (by positivity))⟩

end CriticalCollapse.RrChainD
