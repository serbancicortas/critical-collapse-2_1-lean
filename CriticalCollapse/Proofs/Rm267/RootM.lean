module

public import CriticalCollapse.Proofs.Rm267.Sweep
public import CriticalCollapse.Proofs.Rm267.MixedCollar

@[expose] public section
namespace CriticalCollapse.Rm267
open Set Geom LocRi191 Gcc258

/-- Graph node GT-CONT-M: the
GT-CONT-C data collar has its source width, and bounds on the complement
of its smaller collar imply that every compact backward-past test set lies
in the maximal mixed development. -/
theorem gtContM {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdata : MixedData k Λ u₁ uS X₂ η a₀ XL Ω r φ)
    (d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d) :
    ∃ aN > 0, aN ≤ η ∧
      ∀ (P : Set (ℝ × ℝ)) (c₀ M : ℝ), IsCompact P →
        IsBPast (kM u₁ uS X₂) P → 0 < c₀ →
        (∀ p ∈ (d.domain ∩ P) \
          mixedCollar u₁ uS X₂ (mixedCentreWidth Λ u₁ uS η a₀ / 4) (aN / 2),
          c₀*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M) →
        P ⊆ d.domain := by
  obtain ⟨δ,hδ,hδeq,aN,haN,haη,e,he,_,_,_,_,_⟩ := gtContC hΛ hdata
  subst δ
  obtain ⟨_,m,_,_,hmAll,hmUnique⟩ := gtContU_mixed_of_nonempty hΛ d
  have hdM : d.domain = m.domain := (hmUnique d hmax).1
  have hcol : mixedCollar u₁ uS X₂ (mixedCentreWidth Λ u₁ uS η a₀) aN ⊆ d.domain := by
    rw [← he]
    intro p hp
    rw [hdM]
    exact (hmAll e).1 hp
  refine ⟨aN,haN,haη,?_⟩
  intro P c₀ M hPc hP hc₀ hbound
  have hv : uS < X₂ := by linarith [hdata.eta_right,hdata.eta_pos]
  exact gtContRM_sweep hPc hP.1 d.relativeOpen
    (fun p hp => ⟨(hP.1 hp).1,(hP.1 hp).2.1⟩)
    (gtContSlab_typeM_offCollar d hmax hΛ hdata.u_lt hv hδ haN
      hcol hc₀ hPc hP hbound)

/-- Graph node GT-CONT-M:
bare DM data produce their maximal mixed development and a GT-CONT-C
collar width; off-collar radius and lapse bounds imply inclusion for every
compact backward-past P and every positive c₀. -/
theorem gtContM_of_data {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a₀ : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdata : MixedData k Λ u₁ uS X₂ η a₀ XL Ω r φ) :
    ∃ d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
      (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2),
      IsMaximalBackwardDevelopment d ∧
      d.domain = backwardUnionDomain k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
        centerLine a₀ (fun p => Real.exp (mixedDatum uS a₀ XL p).2.1)
        (fun p => (mixedDatum uS a₀ XL p).1) (fun p => (mixedDatum uS a₀ XL p).2.2) ∧
      ∃ aN > 0, aN ≤ η ∧
        ∀ (P : Set (ℝ × ℝ)) (c₀ M : ℝ), IsCompact P →
          IsBPast (kM u₁ uS X₂) P → 0 < c₀ →
          (∀ p ∈ (d.domain ∩ P) \
            mixedCollar u₁ uS X₂ (mixedCentreWidth Λ u₁ uS η a₀ / 4) (aN / 2),
            c₀*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M) →
          P ⊆ d.domain := by
  obtain ⟨_,_,_,_,_,_,_,_,m,hm,_,hunion,_⟩ := gtContC hΛ hdata
  exact ⟨m,hm,hunion,gtContM hΛ hdata m hm⟩

end CriticalCollapse.Rm267
