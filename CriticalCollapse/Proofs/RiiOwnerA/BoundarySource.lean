module

public import CriticalCollapse.Proofs.RiiOwnerA.ChartRestriction
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapRadius
public import CriticalCollapse.Proofs.Rii283.BoundaryTerms

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1571–1587): both full boundary estimates for
the actual solution and actual RI traces on every nondegenerate source chart.
The standing data parameter A precedes both uniform constants. -/
theorem boundary_energy_on_bootstrap_chart
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let S := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ S Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      ∀ p ∈ E, coordV n (vCurve c Λ p.1) < coordV n p.2 →
      let P := regionIIRect n c Λ uIn p.1 (coordV n p.2)
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      let VC : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
      let uC : ℝ → ℝ := fun V => uCurve c Λ (-|V| ^ (2 * n))
      (∀ W ∈ Icc (VC p.1) (coordV n p.2),
        |partialV P ψ (uC W, W)| ≤ C * |W| ^
          ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1))) ∧
      (∫ W in VC p.1..coordV n p.2, partialV P ψ (uC W, W) ^ 2) ≤
        C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) ∧
      (∀ t ∈ Icc p.1 (uC (coordV n p.2)),
        |partialU P ψ (t, VC t)| ≤ C * |t| ^ (1 - alphaC c)) ∧
      (∫ t in p.1..uC (coordV n p.2), |t| ^ (c ^ 2) * partialU P ψ (t, VC t) ^ 2) ≤
        C * |p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) ∧
      3 + c ^ 2 - 2 * alphaC c = (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
  obtain ⟨UV, hUV, CV, hCV, HV⟩ := Rii283.Universal.boundaryTermDVPsiOnC_of_curveData n hn Λ hΛ A hA
  obtain ⟨UU, hUU, CU, hCU, HU⟩ := Rii283.Universal.boundaryTermDuPsiOnC_of_curveData n hn Λ hΛ A hA
  obtain ⟨UR, hUR, HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  obtain ⟨U, hU, HC⟩ := common_positive_cutoff [UV, UU, UR] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  refine ⟨U, hU, max CV CU, hCV.trans_le (le_max_left _ _), ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E S hSol hData p hp hnd
    P RI θC φC φa ψ VC uC
  have huV : uIn ∈ Ico (-UV) 0 := ⟨by linarith [huIn.1, HC UV (by simp)], huIn.2⟩
  have huU : uIn ∈ Ico (-UU) 0 := ⟨by linarith [huIn.1, HC UU (by simp)], huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith [huIn.1, HC UR (by simp)], huIn.2⟩
  have hRI := HR c hc uIn huR S Ω2 r φ subset_union_left hSol
  have hpP : (p.1, coordV n p.2) ∈ regionIIV n c Λ uIn := ⟨p, hp.1, rfl⟩
  have hSP := solution_on_chart_union hn hc hΛ hTilde hSol hRI.2.1 hp hnd
  obtain ⟨hV, hVI⟩ := HV c hc uIn huV (p.1, coordV n p.2) hpP Ω2 r φ hRI hSP hData
  obtain ⟨hU, hUI, hpow⟩ := HU c hc uIn huU (p.1, coordV n p.2) hpP Ω2 r φ hRI hSP hData
  refine ⟨?_, hVI.trans ?_, ?_, hUI.trans ?_, hpow⟩
  · intro W hW
    exact (hV W hW).trans (mul_le_mul_of_nonneg_right (le_max_left CV CU) (by positivity))
  · exact mul_le_mul_of_nonneg_right (le_max_left CV CU) (by positivity)
  · intro t ht
    exact (hU t ht).trans (mul_le_mul_of_nonneg_right (le_max_right CV CU) (by positivity))
  · exact mul_le_mul_of_nonneg_right (le_max_right CV CU) (by positivity)

end CriticalCollapse.RiiOwnerA
