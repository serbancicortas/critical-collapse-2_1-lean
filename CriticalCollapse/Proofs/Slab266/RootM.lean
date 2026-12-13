module

public import CriticalCollapse.Proofs.Slab266.MixedStep
public import CriticalCollapse.Proofs.Gcc258.Root

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Geom Ap263 LocRi191 Gcc258

/-- Graph node GT-CONT-SLAB, type M: mixed source
data, compact backward-past P and the source radius/lapse bounds give a
single positive width that extends every known u slice. GT-CONT-C supplies
the collar and its constants, and GT-CONT-AP supplies the uniform C1 bound.
All of these precede the choice of s. No collar, trace or gluing premise
is added to the graph-node hypotheses. -/
theorem gtContSlab_typeM {k : ℕ} {Λ u₁ uS X₂ η c₀ M : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdata : MixedData k Λ u₁ uS X₂ η a₀ XL Ω r φ)
    (d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d) (hc₀ : 0 < c₀)
    {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hP : IsBPast (kM u₁ uS X₂) P)
    (hbound : ∀ p ∈ d.domain ∩ P, c₀*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M) :
    ∃ a > 0, ∀ s ∈ Icc u₁ uS,
      P ∩ {p | s < p.1} ⊆ d.domain → P ∩ {p | s-a/2 < p.1} ⊆ d.domain := by
  obtain ⟨δ,hδ,_,aN,haN,_,e,he,_⟩ := gtContC hΛ hdata
  obtain ⟨_,m,_,_,hmAll,hmUnique⟩ := gtContU_mixed_of_nonempty hΛ d
  have hdM : d.domain = m.domain := (hmUnique d hmax).1
  have hcol : mixedCollar u₁ uS X₂ δ aN ⊆ d.domain := by
    rw [← he]
    intro p hp
    rw [hdM]
    exact (hmAll e).1 hp
  obtain ⟨CN,hCN,rN,hrN,hsize,hradius⟩ := gtContC_bounds d hδ haN hcol
  let r₀ := c₀*δ/4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hv : uS < X₂ := by linarith [hdata.eta_right,hdata.eta_pos]
  have hoff : ∀ p ∈ (d.domain ∩ P) \ mixedCollar u₁ uS X₂ (δ/4) (aN/2),
      r₀ ≤ d.radius p ∧ d.lapse p ≤ M := by
    intro p hp
    have hτ : δ/4 ≤ p.2-p.1 := by
      by_contra hh
      exact hp.2 ⟨hP.1 hp.1.2,Or.inl (lt_of_not_ge hh)⟩
    have hmul := mul_le_mul_of_nonneg_left hτ hc₀.le
    exact ⟨by dsimp [r₀]; linarith [(hbound p hp.1).1],(hbound p hp.1).2⟩
  let C₁ := firstOrderBound Λ r₀ (max M 0) (max CN 1) ((uS-u₁)+(X₂-u₁))
  have hC₁ : 0 < C₁ := lt_of_lt_of_le
    (lt_of_lt_of_le zero_lt_one (le_max_right CN 1))
    (firstOrderBound_ge_control (le_max_right _ _)
      (lt_of_lt_of_le zero_lt_one (le_max_right CN 1))
      (by linarith [hdata.u_lt]))
  have hAP := gtContAp_typeM d hΛ hdata.u_lt hv hPc hP hδ haN hr₀ hoff hsize
  exact gtContSlab_mixedStep d hmax hdata.u_lt hv hδ haN hr₀ hrN hC₁ hPc hP
    hcol (fun p hp => (hoff p hp).1) hAP hsize hradius

end CriticalCollapse.Slab266
