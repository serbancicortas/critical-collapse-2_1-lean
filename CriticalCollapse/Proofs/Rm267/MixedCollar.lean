module

public import CriticalCollapse.Proofs.Slab266.MixedStep
public import CriticalCollapse.Proofs.Gcc258.Root

@[expose] public section
namespace CriticalCollapse.Rm267
open Set Geom Ap263 LocRi191 Gcc258

/-- Graph nodes GT-CONT-SLAB and GT-CONT-M:
the GT-CONT-C collar and bounds only on its smaller collar complement
supply a uniform slab width. The collar inclusion is an intermediate
input, discharged from GT-CONT-C in the root criterion. -/
theorem gtContSlab_typeM_offCollar {k : ℕ} {Λ u₁ uS X₂ δ aN : ℝ}
    {a₀ : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ Ωd rd φd) (hmax : IsMaximalBackwardDevelopment d)
    (hΛ : Λ < 0) (hu : u₁ < uS) (hv : uS < X₂)
    (hδ : 0 < δ) (haN : 0 < aN)
    (hcol : mixedCollar u₁ uS X₂ δ aN ⊆ d.domain)
    {P : Set (ℝ × ℝ)} {c₀ M : ℝ}
    (hc₀ : 0 < c₀) (hPc : IsCompact P) (hP : IsBPast (kM u₁ uS X₂) P)
    (hbound : ∀ p ∈ (d.domain ∩ P) \ mixedCollar u₁ uS X₂ (δ/4) (aN/2),
      c₀*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M) :
    ∃ a > 0, ∀ s ∈ Icc u₁ uS,
      P ∩ {p | s < p.1} ⊆ d.domain → P ∩ {p | s-a/2 < p.1} ⊆ d.domain := by
  obtain ⟨CN,hCN,rN,hrN,hsize,hradius⟩ := gtContC_bounds d hδ haN hcol
  let r₀ := c₀*δ/4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hoff : ∀ p ∈ (d.domain ∩ P) \ mixedCollar u₁ uS X₂ (δ/4) (aN/2),
      r₀ ≤ d.radius p ∧ d.lapse p ≤ M := by
    intro p hp
    have hτ : δ/4 ≤ p.2-p.1 := by
      by_contra hh
      exact hp.2 ⟨hP.1 hp.1.2,Or.inl (lt_of_not_ge hh)⟩
    have hmul := mul_le_mul_of_nonneg_left hτ hc₀.le
    exact ⟨by dsimp [r₀]; linarith [(hbound p hp).1],(hbound p hp).2⟩
  let C₁ := firstOrderBound Λ r₀ (max M 0) (max CN 1) ((uS-u₁)+(X₂-u₁))
  have hC₁ : 0 < C₁ := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (le_max_right CN 1))
    (firstOrderBound_ge_control (le_max_right _ _)
      (lt_of_lt_of_le zero_lt_one (le_max_right CN 1))
      (by linarith))
  have hAP := gtContAp_typeM d hΛ hu hv hPc hP hδ haN hr₀ hoff hsize
  exact Slab266.gtContSlab_mixedStep d hmax hu hv hδ haN hr₀ hrN hC₁ hPc hP
    hcol (fun p hp => (hoff p hp).1) hAP hsize hradius

end CriticalCollapse.Rm267
