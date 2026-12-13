module

public import CriticalCollapse.Proofs.B0ChainA.ClosedPasting
public import CriticalCollapse.Proofs.B0ChainA.SolutionPasting

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set

/-- Graph node B0-SOL, full local construction
across C0minus: pure transverse jet matching through three for scalar/log
lapse and four for radius constructs a single C3/C4/C3 solution of ALL FIVE
equations. Both outer V edges and the initial u edge retain within-domain
regularity. The lapse is exponentiated after pasting its logarithm, preserving
positivity without a new hypothesis about the pasted field. -/
theorem b0Sol_paste_closed_rectangles {I : Set ℝ} (hI : I.OrdConnected)
    (hInt : I.Nontrivial) {a b Λ : ℝ} (ha : a < 0) (hb : 0 < b)
    {Ωm rm φm Ωp rp φp : ℝ × ℝ → ℝ}
    (hm : IsDoubleNullSolution 3 Λ (I ×ˢ Icc a 0) Ωm rm φm)
    (hp : IsDoubleNullSolution 3 Λ (I ×ˢ Icc 0 b) Ωp rp φp)
    (hφ : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ I,
      (partialV (I ×ˢ Icc a 0))^[j] φm (u,0) =
        (partialV (I ×ˢ Icc 0 b))^[j] φp (u,0))
    (hl : ∀ j : ℕ, j ≤ 3 → ∀ u ∈ I,
      (partialV (I ×ˢ Icc a 0))^[j] (fun p => Real.log (Ωm p)) (u,0) =
        (partialV (I ×ˢ Icc 0 b))^[j] (fun p => Real.log (Ωp p)) (u,0))
    (hr : ∀ j : ℕ, j ≤ 4 → ∀ u ∈ I,
      (partialV (I ×ˢ Icc a 0))^[j] rm (u,0) =
        (partialV (I ×ˢ Icc 0 b))^[j] rp (u,0)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (EqOn Ω Ωm (I ×ˢ Icc a 0) ∧ EqOn r rm (I ×ˢ Icc a 0) ∧
        EqOn φ φm (I ×ˢ Icc a 0)) ∧
      (EqOn Ω Ωp (I ×ˢ Icc 0 b) ∧ EqOn r rp (I ×ˢ Icc 0 b) ∧
        EqOn φ φp (I ×ˢ Icc 0 b)) ∧
      IsDoubleNullSolution 3 Λ (I ×ˢ Icc a b) Ω r φ := by
  obtain ⟨φ,hφm,hφp,hφc⟩ := paste_closed_fields hI hInt ha hb 3
    hm.2.2.2.2.1 hp.2.2.2.2.1 hφ
  obtain ⟨r,hrm,hrp,hrc⟩ := paste_closed_fields hI hInt ha hb 4
    hm.2.2.2.1 hp.2.2.2.1 hr
  have hlm : ContDiffOn ℝ 3 (fun p => Real.log (Ωm p)) (I ×ˢ Icc a 0) :=
    hm.2.2.1.log (fun p hp => (hm.2.2.2.2.2.1 p hp).ne')
  have hlp : ContDiffOn ℝ 3 (fun p => Real.log (Ωp p)) (I ×ˢ Icc 0 b) :=
    hp.2.2.1.log (fun p hq => (hp.2.2.2.2.2.1 p hq).ne')
  obtain ⟨l,helm,help,hlc⟩ := paste_closed_fields hI hInt ha hb 3 hlm hlp hl
  let Ω : ℝ × ℝ → ℝ := fun p => Real.exp (l p)
  have hΩm : EqOn Ω Ωm (I ×ˢ Icc a 0) := by
    intro p hp
    change Real.exp (l p) = Ωm p
    rw [helm hp,Real.exp_log (hm.2.2.2.2.2.1 p hp)]
  have hΩp : EqOn Ω Ωp (I ×ˢ Icc 0 b) := by
    intro p hq
    change Real.exp (l p) = Ωp p
    rw [help hq,Real.exp_log (hp.2.2.2.2.2.1 p hq)]
  have hU : (I ×ˢ Icc a 0) ∪ (I ×ˢ Icc 0 b) = I ×ˢ Icc a b := by
    ext p
    simp only [mem_union,mem_prod,mem_Icc]
    constructor
    · rintro (⟨hi,hlo,hup⟩ | ⟨hi,hlo,hup⟩)
      · exact ⟨hi,hlo,hup.trans hb.le⟩
      · exact ⟨hi,ha.le.trans hlo,hup⟩
    · rintro ⟨hi,hlo,hup⟩
      by_cases hz : p.2 ≤ 0
      · exact Or.inl ⟨hi,hlo,hz⟩
      · exact Or.inr ⟨hi,(not_le.mp hz).le,hup⟩
  refine ⟨Ω,r,φ,⟨hΩm,hrm,hφm⟩,⟨hΩp,hrp,hφp⟩,?_⟩
  rw [← hU]
  apply glue_solution_of_field_agreement hm hp ⟨hΩm,hrm,hφm⟩ ⟨hΩp,hrp,hφp⟩
  · rw [hU]; exact hlc.exp
  · rw [hU]; exact hrc
  · rw [hU]; exact hφc

end CriticalCollapse.B0ChainA
