module

public import CriticalCollapse.Proofs.Spr247.Graph

@[expose] public section

namespace CriticalCollapse.Spr247
open Set Filter Topology Geom Sst246

/-- Graph node SPB-ACH: standing `Λ < 0`
; (H): `D` a maximal classical `C³` development with
`b_Γ = {(t*,t*)}`, `t* < 2 r_in` (`t* > 0` is derived). "Spacelike" means strict achronality. For distinct `q, q'` in `𝓑` and also in `G = 𝓑 ∪ 𝓘_T`
(`𝓘_T := ((closure D \ D) ∩ I_T) \ (𝓑₀ ∪ b_Γ)`, L.0.2, `I_T = {v = 2 r_in} ∩ T`),
`(u_q - u_q')(v_q - v_q') < 0`. -/
theorem spbAch {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {tS : ℝ} (hb : centerEndpoint D = {((tS, tS) : ℝ × ℝ)}) (htS : tS < 2 * rIn) :
    (∀ q ∈ singularBoundary rIn D, ∀ q' ∈ singularBoundary rIn D, q ≠ q' →
      (q.1 - q'.1) * (q.2 - q'.2) < 0) ∧
    (∀ q ∈ singularBoundary rIn D ∪
        (((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) \
          (centralSingularBoundary D ∪ centerEndpoint D)),
      ∀ q' ∈ singularBoundary rIn D ∪
        (((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) \
          (centralSingularBoundary D ∪ centerEndpoint D)),
      q ≠ q' → (q.1 - q'.1) * (q.2 - q'.2) < 0) := by
  classical
  have h0 : 0 < tS := tStar_pos hm.1 hb
  obtain ⟨-, uE, -, -, hanti, -, -, -, hB, hIT, -, -, -, -⟩ := spbStruct hm hΛ hb h0 htS
  have hG : ∀ q ∈ singularBoundary rIn D ∪
        (((closure D \ D) ∩ {q | q ∈ domainOfDependence rIn ∧ q.2 = 2 * rIn}) \
          (centralSingularBoundary D ∪ centerEndpoint D)),
      uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1 := by
    intro q hq
    rcases hq with hq | hq
    · rw [hB] at hq
      exact ⟨hq.1.le, hq.2.1, hq.2.2⟩
    · rw [hIT] at hq
      exact hq.1
  have key : ∀ q q' : ℝ × ℝ, (uE ≤ q.1 ∧ q.1 < tS ∧ q.2 = sliceBeta rIn D q.1) →
      (uE ≤ q'.1 ∧ q'.1 < tS ∧ q'.2 = sliceBeta rIn D q'.1) → q ≠ q' →
      (q.1 - q'.1) * (q.2 - q'.2) < 0 := by
    intro q q' hq hq' hne
    have h1 : q.1 ≠ q'.1 := by
      intro he
      apply hne
      ext
      · exact he
      · rw [hq.2.2, hq'.2.2, he]
    rcases lt_or_gt_of_ne h1 with h | h
    · have := hanti ⟨hq.1, hq.2.1⟩ ⟨hq'.1, hq'.2.1⟩ h
      rw [← hq.2.2, ← hq'.2.2] at this
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · have := hanti ⟨hq'.1, hq'.2.1⟩ ⟨hq.1, hq.2.1⟩ h
      rw [← hq.2.2, ← hq'.2.2] at this
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  refine ⟨fun q hq q' hq' hne => key q q' (hG q (Or.inl hq)) (hG q' (Or.inl hq')) hne,
    fun q hq q' hq' hne => key q q' (hG q hq) (hG q' hq') hne⟩

end CriticalCollapse.Spr247
