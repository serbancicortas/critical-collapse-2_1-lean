module

public import CriticalCollapse.Proofs.Vc218.EnlargeLeft
public import CriticalCollapse.Proofs.Vc218.EnlargeTop

@[expose] public section
namespace CriticalCollapse.Vc218
open Set LocRi191 C3x213

/-- Graph node GT-CONT-RM (proof L.683–702): the
remaining outer corner belongs to the maximal mixed development. Enlarge
one available direction by a positive-overlap strip, then apply the proved
non-corner inclusion to the enlarged rectangle development. -/
theorem gtContRM_corner {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar)
    (hc : (u₁,ξ₂) ∈ e.domain) : (u₁,ξ₂) ∈ d.domain := by
  have hcR := e.sub hc
  by_cases hu0 : u₁ = u₂
  · exact hdata (Or.inl ⟨hu0,hcR.2⟩)
  by_cases hv0 : ξ₁ = ξ₂
  · exact hdata (Or.inr ⟨hcR.1,hv0.symm⟩)
  have hu12 : u₁ < u₂ := lt_of_le_of_ne hcR.1.2 hu0
  have hξ12 : ξ₁ < ξ₂ := lt_of_le_of_ne hcR.2.1 hv0
  have hM : uM ≤ u₁ := (hR hcR).1.1
  have hX : ξ₂ ≤ XM := (hR hcR).1.2.2.2
  rcases lt_or_eq_of_le hM with hM | hM
  · obtain ⟨uA,hAM,hA1,hRA,hDA,f,hf,-⟩ :=
      gtContRM_leftEnlarge d hR hdata e hM hu12 hξ12 hc
    have hcF : (u₁,ξ₂) ∈ f.domain := by
      rw [hf]
      exact ⟨⟨hA1.le,hu12.le⟩,hξ12.le,le_rfl⟩
    exact (gtContRM_offCorner hu hv d hmax hRA hDA f).2.1 _ hcF (by
      intro he
      have he1 := congrArg Prod.fst he
      exact hA1.ne he1.symm)
  · rcases lt_or_eq_of_le hX with hX | hX
    · obtain ⟨ξA,h2A,hAX,hRA,hDA,f,hf,-⟩ :=
        gtContRM_topEnlarge d hR hdata e hX hu12 hξ12 hc
      have hcF : (u₁,ξ₂) ∈ f.domain := by
        rw [hf]
        exact ⟨⟨le_rfl,hu12.le⟩,hξ12.le,h2A.le⟩
      exact (gtContRM_offCorner hu hv d hmax hRA hDA f).2.1 _ hcF (by
        intro he
        have he2 := congrArg Prod.snd he
        exact h2A.ne he2)
    · exact (gtContRM_of_boundaryEdges hu hv d hmax hR hdata hM.symm hX e).2 hc

/-- Graph node GT-CONT-RM (proof L.683–702): for every
rectangle R′ contained in K_M minus the centre with its two data edges in
D_max, the induced rectangle solution equals the mixed solution on the full
overlap, and its entire closed development is contained in D_max. This holds
for every induced backward development, hence for its maximal development. -/
theorem gtContRM {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar) :
    (EqOn e.lapse d.lapse (e.domain ∩ d.domain) ∧
      EqOn e.radius d.radius (e.domain ∩ d.domain) ∧
      EqOn e.scalar d.scalar (e.domain ∩ d.domain)) ∧
    e.domain ⊆ d.domain := by
  have hoff := gtContRM_offCorner hu hv d hmax hR hdata e
  refine ⟨hoff.1,?_⟩
  intro p hp
  by_cases hn : p ≠ (u₁,ξ₂)
  · exact hoff.2.1 p hp hn
  · have hpEq : p = (u₁,ξ₂) := not_ne_iff.mp hn
    subst p
    exact gtContRM_corner hu hv d hmax hR hdata e hp

end CriticalCollapse.Vc218
