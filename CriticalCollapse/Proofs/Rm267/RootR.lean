module

public import CriticalCollapse.Proofs.Rm267.Sweep
public import CriticalCollapse.Proofs.Slab266.RootR
public import CriticalCollapse.Proofs.C3xCont212.Collar

@[expose] public section
namespace CriticalCollapse.Rm267
open Set Geom LocRi191 C3xCont212

/-- Graph node GT-CONT-R: on a compact
backward-past rectangle test set, the positive radius lower bound and the
squared-lapse upper bound imply inclusion in the maximal development.
The three classical regularity clauses hold up to the boundary of P,
with the source's within-domain convention. -/
theorem gtContR {k : ℕ} {Λ u₁ u₂ v₁ v₂ r₀ M : ℝ}
    {a₀ : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂)
      ∅ a₀ Ωd rd φd) (hmax : IsMaximalBackwardDevelopment d)
    (hΛ : Λ < 0) (hr₀ : 0 < r₀)
    {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hP : IsBPast (kR u₁ u₂ v₁ v₂) P)
    (hbound : ∀ p ∈ d.domain ∩ P, r₀ ≤ d.radius p ∧ d.lapse p ≤ M) :
    P ⊆ d.domain ∧ ContDiffOn ℝ k d.lapse P ∧
      ContDiffOn ℝ (k+1 : ℕ) d.radius P ∧ ContDiffOn ℝ k d.scalar P := by
  have hsub : P ⊆ d.domain := gtContRM_sweep hPc hP.1 d.relativeOpen
    (fun p hp => (hP.1 hp).1)
    (Slab266.gtContSlab_typeR d hmax hΛ hr₀ hPc hP hbound)
  exact ⟨hsub,d.solution.2.2.1.mono hsub,d.solution.2.2.2.1.mono hsub,
    d.solution.2.2.2.2.1.mono hsub⟩

/-- Graph node GT-CONT-R:
bare DR data produce their maximal union, and for every compact backward-past
P the source radius/lapse bounds give inclusion and classical regularity
on all of P. GT-CONT-R0 supplies nonemptiness internally. -/
theorem gtContR_of_data {k : ℕ} {Λ u₁ u₂ v₁ v₂ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hdata : RectangleData k u₁ u₂ v₁ v₂ XB XL) (hΛ : Λ < 0) :
    ∃ d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂)
      ∅ (fun _ => 0) (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
      (fun p => (rectangleDatum u₂ XB XL p).1)
      (fun p => (rectangleDatum u₂ XB XL p).2.2),
      IsMaximalBackwardDevelopment d ∧
      d.domain = backwardUnionDomain k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂)
        ∅ (fun _ => 0) (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
        (fun p => (rectangleDatum u₂ XB XL p).1)
        (fun p => (rectangleDatum u₂ XB XL p).2.2) ∧
      ∀ (P : Set (ℝ × ℝ)) (r₀ M : ℝ), IsCompact P →
        IsBPast (kR u₁ u₂ v₁ v₂) P → 0 < r₀ →
        (∀ p ∈ d.domain ∩ P, r₀ ≤ d.radius p ∧ d.lapse p ≤ M) →
        P ⊆ d.domain ∧ ContDiffOn ℝ k d.lapse P ∧
          ContDiffOn ℝ (k+1 : ℕ) d.radius P ∧ ContDiffOn ℝ k d.scalar P := by
  obtain ⟨_,_,_,_,_,_,⟨m,hm,_,hunion⟩,_⟩ := gtContR0 (Λ := Λ) hdata
  refine ⟨m,hm,hunion,?_⟩
  intro P r₀ M hPc hP hr₀ hbound
  exact gtContR m hm hΛ hr₀ hPc hP hbound

end CriticalCollapse.Rm267
