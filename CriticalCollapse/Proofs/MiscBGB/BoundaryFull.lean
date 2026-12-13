module

public import CriticalCollapse.Proofs.MiscBGB.Boundary

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set

/-- Graph node SW2-BDRY, including every assertion
of source parts (a)–(f). The first seven clauses retain graph order;
the remaining clauses expose the centre segment, its closure, the
endpoint distinctness, and the nonempty central boundary reaching I_T. -/
theorem sw2Bdry_full {R s : ℝ} (hs : 0 < s) (hsR : s < 2 * R) :
    let T := domainOfDependence R
    let D := T ∩ {p : ℝ × ℝ | p.1 < s}
    let IT := T ∩ {p : ℝ × ℝ | p.2 = 2 * R}
    closure D = T ∩ {p : ℝ × ℝ | p.1 ≤ s} ∧
    closure D \ D = {s} ×ˢ Icc s (2 * R) ∧
    centerEndpoint D = {(s, s)} ∧
    centralSingularBoundary D = {s} ×ˢ Ioc s (2 * R) ∧
    singularBoundary R D = ∅ ∧
    D ≠ T ∧
    D ∩ IT = Ico 0 s ×ˢ {2 * R} ∧
    D ∩ centerLine = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < s ∧ p.1 = p.2} ∧
    closure (D ∩ centerLine) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ s ∧ p.1 = p.2} ∧
    (s, s) ≠ (2 * R, 2 * R) ∧
    (centralSingularBoundary D).Nonempty ∧
    (s, 2 * R) ∈ centralSingularBoundary D ∧
    (s, 2 * R) ∈ IT := by
  dsimp only
  obtain ⟨hc, hd, he, hb, hz, hn, hi⟩ := sw2Bdry hs hsR
  refine ⟨hc, hd, he, hb, hz, hn, hi, ?_,
    truncatedTriangle_center_closure hs hsR, ?_, ?_, ?_, ?_⟩
  · ext p
    change ((0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 2 * R) ∧ p.1 < s) ∧ p.1 = p.2 ↔ _
    constructor
    · rintro ⟨⟨hp, ht⟩, heq⟩
      exact ⟨hp.1, ht, heq⟩
    · rintro ⟨h0, ht, heq⟩
      exact ⟨⟨⟨h0, heq.le, by linarith⟩, ht⟩, heq⟩
  · intro h
    exact hsR.ne (congrArg Prod.fst h)
  · rw [hb]
    exact ⟨(s, 2 * R), rfl, hsR, le_rfl⟩
  · rw [hb]
    exact ⟨rfl, hsR, le_rfl⟩
  · exact ⟨⟨hs.le, hsR.le, le_rfl⟩, rfl⟩

end CriticalCollapse.MiscBGB
