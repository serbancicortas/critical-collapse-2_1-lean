module

public import CriticalCollapse.Proofs.P66ExtB.Coordinates

@[expose] public section

namespace CriticalCollapse.P66ExtB

open Set

/-- Graph node BNASM-CINEXT (BNASM-CLOSE §5.2): the fixed initial cone
in the Bondi image has radial domain equal to the image of its outgoing
label interval under the actual radius. -/
theorem fixedUSlice_bondiImage {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {u : ℝ} :
    BondiConv2.fixedUSlice (Gt36.bondiMap r '' D) u =
      (fun v => r (u,v)) '' BondiConv2.fixedUSlice D u := by
  ext ρ
  change (u,ρ) ∈ Gt36.bondiMap r '' D ↔ _
  constructor
  · rintro ⟨⟨u',v⟩,hp,heq⟩
    change (u',r (u',v)) = (u,ρ) at heq
    have hu : u' = u := congrArg Prod.fst heq
    subst u'
    exact ⟨v,hp,congrArg Prod.snd heq⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(u,v),hv,rfl⟩

/-- Graph node BNASM-CINEXT (BNASM-CLOSE §5.2): a full initial-cone
radial scalar and the scalar read in the exterior chart have the same
within-domain jets on the exterior radial image, including both ends.
The trace identity is in the outgoing label and therefore also applies
when the full cone uses a different outgoing coordinate. -/
theorem incomingRadialJet_from_trace {I : Set ℝ} {R ψ f : ℝ → ℝ}
    {a b c d : ℝ} {j : ℕ}
    (hab : a < b) (hcd : c < d) (himage : R '' I = Icc c d)
    (hsub : Icc c d ⊆ Icc a b)
    (hf : ContDiffOn ℝ j f (Icc a b))
    (htrace : EqOn (f ∘ R) ψ I) :
    ∀ ρ ∈ R '' I,
      iteratedDerivWithin j (ψ ∘ Function.invFunOn R I) (Icc c d) ρ =
        iteratedDerivWithin j f (Icc a b) ρ := by
  have heq : EqOn (ψ ∘ Function.invFunOn R I) f (Icc c d) := by
    intro ρ hρ
    rw [← himage] at hρ
    obtain ⟨hv, hR⟩ := Function.invFunOn_pos hρ
    exact ((htrace hv).symm.trans (congrArg f hR))
  intro ρ hρ
  rw [himage] at hρ
  calc
    _ = iteratedDerivWithin j f (Icc c d) ρ :=
      iteratedDerivWithin_congr heq hρ
    _ = iteratedDerivWithin j f (Icc a b) ρ := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hcd)
        (uniqueDiffOn_Icc hab) hf hρ]

end CriticalCollapse.P66ExtB
