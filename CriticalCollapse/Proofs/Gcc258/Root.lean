module

public import CriticalCollapse.Proofs.Gcc258.Construction
public import CriticalCollapse.Proofs.Gcc258.Bounds

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set LocRi191

/-- Graph node GT-CONT-C (proof L.285–325):
mixed data alone produce a classical backward collar development, contained
in the maximal mixed development. Its compact half-collar has a finite C1
bound for (r,log Omega²,phi), and a strictly positive radius bound away from
the centre. The centre width is the explicit whole-C²-datum choice; the
cone width uses only the C1 data norms, side lengths and positive data gaps
through the landed GT-10 strip construction. No solution-existence premise
or higher-norm smallness assumption is added. -/
theorem gtContC {k : ℕ} {Λ u₁ uS X₂ η : ℝ} {a : ℝ → ℝ}
    {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : MixedData k Λ u₁ uS X₂ η a XL Ω r φ) :
    ∃ δc > 0, δc = mixedCentreWidth Λ u₁ uS η a ∧
      ∃ aN > 0, aN ≤ η ∧
        ∃ d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂)
          centerLine a (fun p => Real.exp (mixedDatum uS a XL p).2.1)
          (fun p => (mixedDatum uS a XL p).1) (fun p => (mixedDatum uS a XL p).2.2),
          d.domain = mixedCollar u₁ uS X₂ δc aN ∧
          ∃ m : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂)
            centerLine a (fun p => Real.exp (mixedDatum uS a XL p).2.1)
            (fun p => (mixedDatum uS a XL p).1) (fun p => (mixedDatum uS a XL p).2.2),
            IsMaximalBackwardDevelopment m ∧ d.domain ⊆ m.domain ∧
            m.domain = backwardUnionDomain k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂)
              centerLine a (fun p => Real.exp (mixedDatum uS a XL p).2.1)
              (fun p => (mixedDatum uS a XL p).1) (fun p => (mixedDatum uS a XL p).2.2) ∧
            ∃ CN > 0, ∃ rN > 0,
              (∀ p ∈ closure (mixedCollar u₁ uS X₂ (δc/2) (aN/2)),
                |m.radius p| + |Real.log (m.lapse p)| + |m.scalar p| +
                |partialU m.domain m.radius p| + |partialU m.domain (fun q => Real.log (m.lapse q)) p| +
                |partialU m.domain m.scalar p| + |partialV m.domain m.radius p| +
                |partialV m.domain (fun q => Real.log (m.lapse q)) p| + |partialV m.domain m.scalar p| ≤ CN) ∧
              (∀ p ∈ closure (mixedCollar u₁ uS X₂ (δc/2) (aN/2)),
                δc/4 ≤ p.2-p.1 → rN ≤ m.radius p) := by
  obtain ⟨aN,haN,haη,d,hd⟩ := gtContC_construct hΛ h
  obtain ⟨_,m,hmU,hmMax,hmAll,_⟩ := gtContU_mixed_of_nonempty hΛ d
  have hsub : mixedCollar u₁ uS X₂ (mixedCentreWidth Λ u₁ uS η a) aN ⊆ m.domain := by
    rw [← hd]
    exact (hmAll d).1
  have hδ := (gtContC_centreWidth (Λ := Λ) (u₁ := u₁) (uS := uS) (a := a) h.eta_pos).1
  refine ⟨mixedCentreWidth Λ u₁ uS η a,hδ,rfl,aN,haN,by linarith [h.eta_pos],
    d,hd,m,hmMax,(hmAll d).1,hmU,?_⟩
  exact gtContC_bounds m hδ haN hsub

end CriticalCollapse.Gcc258
