module

public import CriticalCollapse.Proofs.LocRi191.BackwardUnion
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set

/-- Graph node GT-CONT-U, rectangle form:
(a) overlap uniqueness, (b) the glued union is a backward development, and
(c) it is the unique maximal member and contains every member as a restriction.
The supplied member is the source's backward development; construction of such
a member from the bare data is the separate non-vacuity obligation. -/
theorem gtContU_rectangle_of_nonempty {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d₀ : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd) :
    (∀ d e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd,
      EqOn d.lapse e.lapse (d.domain ∩ e.domain) ∧
        EqOn d.radius e.radius (d.domain ∩ e.domain) ∧
        EqOn d.scalar e.scalar (d.domain ∩ e.domain)) ∧
    ∃ m : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd,
      m.domain = backwardUnionDomain k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd ∧
      IsMaximalBackwardDevelopment m ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd,
        d.domain ⊆ m.domain ∧ EqOn m.lapse d.lapse d.domain ∧
          EqOn m.radius d.radius d.domain ∧ EqOn m.scalar d.scalar d.domain) ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a Ωd rd φd,
        IsMaximalBackwardDevelopment d → d.domain = m.domain ∧
          EqOn d.lapse m.lapse d.domain ∧ EqOn d.radius m.radius d.domain ∧
          EqOn d.scalar m.scalar d.domain) := by
  exact ⟨gtContU_rectangle_overlap, gtContU_union_of_overlapAgreement d₀ (gtContU_rectangle_overlap)⟩

/-- Graph node GT-CONT-U, mixed form:
(a) overlap uniqueness, (b) the glued union is a backward development, and
(c) it is the unique maximal member and contains every member as a restriction.
The supplied member is the source's backward development; construction of such
a member from the bare data is the separate non-vacuity obligation. -/
theorem gtContU_mixed_of_nonempty {k : ℕ} {Λ u₁ uS X₂ : ℝ} (hΛ : Λ < 0)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d₀ : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd) :
    (∀ d e : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd,
      EqOn d.lapse e.lapse (d.domain ∩ e.domain) ∧
        EqOn d.radius e.radius (d.domain ∩ e.domain) ∧
        EqOn d.scalar e.scalar (d.domain ∩ e.domain)) ∧
    ∃ m : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd,
      m.domain = backwardUnionDomain k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd ∧
      IsMaximalBackwardDevelopment m ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd,
        d.domain ⊆ m.domain ∧ EqOn m.lapse d.lapse d.domain ∧
          EqOn m.radius d.radius d.domain ∧ EqOn m.scalar d.scalar d.domain) ∧
      (∀ d : BackwardDevelopment k Λ (Geom.kM u₁ uS X₂) (Geom.dataM u₁ uS X₂) centerLine a Ωd rd φd,
        IsMaximalBackwardDevelopment d → d.domain = m.domain ∧
          EqOn d.lapse m.lapse d.domain ∧ EqOn d.radius m.radius d.domain ∧
          EqOn d.scalar m.scalar d.domain) := by
  exact ⟨gtContU_mixed_overlap hΛ, gtContU_union_of_overlapAgreement d₀ (gtContU_mixed_overlap hΛ)⟩

end CriticalCollapse.LocRi191
