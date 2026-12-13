module

public import CriticalCollapse.Proofs.CovRootA.Jets
public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.Mono.CovReg

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0 B0x287 Elem

/-- Graph node COV-RESTRICT-DERIVED, complete B0-RPOS
clause: the same radius and all quantitative exterior lower bounds restrict. -/
theorem covRestrictDerived_rpos {n : ℕ} {uIn u1 V0 : ℝ} {r : ℝ × ℝ → ℝ}
    (hu1 : u1 ∈ Ico uIn 0)
    (hB0RPOS :
      (∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < r p) ∧
      ∀ p ∈ regionExt uIn V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) :
    (∀ p ∈ b0P n u1 V0 \ B0x287.gammaP n u1, 0 < r p) ∧
    ∀ p ∈ regionExt u1 V0,
      r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2 := by
  constructor
  · intro p hp
    apply hB0RPOS.1 p
    refine ⟨⟨hu1.1.trans hp.1.1, hp.1.2⟩, ?_⟩
    intro hΓ
    exact hp.2 ⟨hp.1.1, hp.1.2.1, hΓ.2.2⟩
  · intro p hp
    exact hB0RPOS.2 p ⟨hu1.1.trans hp.1, hp.2⟩

/-- Graph node COV-RESTRICT-DERIVED, complete B0-EXTPOS
clause: transport the frozen exterior partialV to the smaller rectangle before
restricting the positive lower bound. The C4 radius is a standing B0-SOL clause. -/
theorem covRestrictDerived_extpos {n : ℕ} {κ uIn u1 V0 : ℝ} {r : ℝ × ℝ → ℝ}
    (hu1 : u1 ∈ Ico uIn 0) (hV0 : 0 < V0)
    (hr : ContDiffOn ℝ 4 r (b0P n uIn V0))
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) :
    ∀ p ∈ regionExt u1 V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt u1 V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) := by
  have hsub : regionExt u1 V0 ⊆ regionExt uIn V0 := fun p hp =>
    ⟨hu1.1.trans hp.1, hp.2⟩
  have hext : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1, hp.2.1, (b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
  intro p hp
  rw [Model2.partialV_subset hsub (uniqueDiffOn_regionExt hV0) hp
    ((hr.mono hext).differentiableOn (by norm_num) p (hsub hp))]
  exact hB0EXTPOS p (hsub hp)

end CriticalCollapse.CovRootA
