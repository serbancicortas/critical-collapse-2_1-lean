module

public import CriticalCollapse.Proofs.Paste1D.Paste1D
public import CriticalCollapse.Proofs.Ode2.BN08Transport
public import CriticalCollapse.Proofs.Ext.LinearODE
public import CriticalCollapse.Proofs.Calc.Paste

@[expose] public section

/-!
Componentwise field carrier and pasting steps for BN-08. The PDE transport equations and their
transverse-jet agreement are the remaining analytic input.
-/

namespace CriticalCollapse
namespace Ode3

open Set

/-- Graph node BN-08 (BRANCH-NEGATIVE L276-L282), proof step: transport uniqueness applies
independently at every transverse order once the common regular linear systems and initial jets
have been established. The PDE derivation of those systems remains part of BN-08. -/
theorem bn08_transport_all_orders
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b τ : ℝ} {k : ℕ} {Aop : ℕ → ℝ → E →L[ℝ] E}
    {f y z : ℕ → ℝ → E}
    (hA : ∀ i ≤ k, ContinuousOn (Aop i) (Set.Icc a b))
    (hτ : τ ∈ Set.Icc a b)
    (hy : ∀ i ≤ k, ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (y i) (Aop i t (y i t) + f i t) (Set.Icc a b) t)
    (hz : ∀ i ≤ k, ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (z i) (Aop i t (z i t) + f i t) (Set.Icc a b) t)
    (hinit : ∀ i ≤ k, y i τ = z i τ) :
    ∀ i ≤ k, Set.EqOn (y i) (z i) (Set.Icc a b) := by
  intro i hi
  exact CriticalCollapse.Ext.linearODE_unique (hA i hi) hτ (hy i hi) (hz i hi) (hinit i hi)

/-- Graph node BN-08 (BRANCH-NEGATIVE L276-L282), induction step for the transverse jets. If
the source at order `i` depends only on orders below `i`, then agreement of the initial jets and
the corresponding linear transport equations propagates agreement at every order `i ≤ k`. The
actual source functions and their PDE derivation remain to be supplied for BN-08. -/
theorem bn08_triangular_transport_induction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b τ : ℝ} {k : ℕ} {Aop : ℕ → ℝ → E →L[ℝ] E}
    {F : ℕ → ℝ → (ℕ → ℝ → E) → E}
    {y z : ℕ → ℝ → E}
    (hA : ∀ i ≤ k, ContinuousOn (Aop i) (Set.Icc a b))
    (hτ : τ ∈ Set.Icc a b)
    (htri : ∀ i ≤ k, ∀ t, (∀ j < i, y j t = z j t) → F i t y = F i t z)
    (hy : ∀ i ≤ k, ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (y i) (Aop i t (y i t) + F i t y) (Set.Icc a b) t)
    (hz : ∀ i ≤ k, ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (z i) (Aop i t (z i t) + F i t z) (Set.Icc a b) t)
    (hinit : ∀ i ≤ k, y i τ = z i τ) :
    ∀ i ≤ k, Set.EqOn (y i) (z i) (Set.Icc a b) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hsource : ∀ t ∈ Set.Icc a b, F i t y = F i t z := by
        intro t ht
        apply htri i hi t
        intro j hji
        have hj : j ≤ k := le_trans (Nat.le_of_lt hji) hi
        exact ih j hji hj ht
      have hz' : ∀ t ∈ Set.Icc a b,
          HasDerivWithinAt (z i) (Aop i t (z i t) + F i t y) (Set.Icc a b) t := by
        intro t ht
        have hzt := hz i hi t ht
        rw [← hsource t ht] at hzt
        exact hzt
      exact CriticalCollapse.Ext.linearODE_unique (hA i hi) hτ (hy i hi) hz' (hinit i hi)

/-- Minimal piecewise carrier for one scalar field across the null segment `x = x₀`, using
coordinates `(y, x)` with `y` along the segment; the left closed side is chosen on the interface.
This spells out the glued field in BN-08 (BRANCH-NEGATIVE L270-L275); `Omega²`, `r`, and `phi`
are each glued by this same construction. -/
noncomputable def bn08Glue (x₀ : ℝ) (left right : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => if p.2 ≤ x₀ then left p else right p

/-- Graph node BN-08 (BRANCH-NEGATIVE L270-L275), proof step: on the interface the glued field
takes the left trace; matching traces identify it
with the right trace as well. -/
theorem bn08Glue_interface {x₀ : ℝ} {left right : ℝ × ℝ → ℝ}
    (hmatch : ∀ y, left (y, x₀) = right (y, x₀)) (y : ℝ) :
    bn08Glue x₀ left right (y, x₀) = left (y, x₀) ∧
      bn08Glue x₀ left right (y, x₀) = right (y, x₀) := by
  simp [bn08Glue, hmatch y]

/-- Graph node BN-08 (BRANCH-NEGATIVE L270-L282), proof step: continuous fields on the two closed
half-planes with matching traces yield a continuous piecewise field on their union. -/
theorem bn08_glue_continuous {x₀ : ℝ} {left right : ℝ × ℝ → ℝ}
    (hleft : ContDiffOn ℝ 0 left {p | p.2 ≤ x₀})
    (hright : ContDiffOn ℝ 0 right {p | x₀ ≤ p.2})
    (hmatch : ∀ y, left (y, x₀) = right (y, x₀)) :
    ContinuousOn (bn08Glue x₀ left right) Set.univ := by
  let L : Set (ℝ × ℝ) := {p | p.2 ≤ x₀}
  let R : Set (ℝ × ℝ) := {p | x₀ ≤ p.2}
  have hL : ContinuousOn (bn08Glue x₀ left right) L := by
    apply (contDiffOn_zero.mp hleft).congr
    intro p hp
    change p.2 ≤ x₀ at hp
    simp [bn08Glue, hp]
  have hR : ContinuousOn (bn08Glue x₀ left right) R := by
    apply (contDiffOn_zero.mp hright).congr
    intro p hp
    change x₀ ≤ p.2 at hp
    by_cases heq : p.2 = x₀
    · have hp' : p = (p.1, x₀) := by ext <;> simp [heq]
      rw [hp']
      simp [bn08Glue, hmatch p.1]
    · have hlt : x₀ < p.2 := lt_of_le_of_ne hp (Ne.symm heq)
      simp [bn08Glue, not_le.mpr hlt]
  have hcover : L ∪ R = Set.univ := by
    ext p
    change (p.2 ≤ x₀ ∨ x₀ ≤ p.2) ↔ True
    exact ⟨fun _ => trivial, fun _ => le_total p.2 x₀⟩
  rw [← hcover]
  exact hL.union_of_isClosed hR (isClosed_le continuous_snd continuous_const)
    (isClosed_le continuous_const continuous_snd)

/-- Graph node BN-08 (BRANCH-NEGATIVE L276-L282), proof step: a common derivative on the two
closed half-planes is a full derivative of the glued field on their union. -/
theorem bn08_glue_fderiv_at {x₀ : ℝ} {left right : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ}
    (hleft : HasFDerivWithinAt (bn08Glue x₀ left right) F'
      {q | q.2 ≤ x₀} p)
    (hright : HasFDerivWithinAt (bn08Glue x₀ left right) F'
      {q | x₀ ≤ q.2} p) :
    HasFDerivAt (bn08Glue x₀ left right) F' p := by
  have hcover : {q : ℝ × ℝ | q.2 ≤ x₀} ∪ {q | x₀ ≤ q.2} = Set.univ := by
    ext q
    change (q.2 ≤ x₀ ∨ x₀ ≤ q.2) ↔ True
    exact ⟨fun _ => trivial, fun _ => le_total q.2 x₀⟩
  have h := HasFDerivWithinAt.union hleft hright
  rw [hcover] at h
  exact h.hasFDerivAt (by simp)

/-- Graph node BN-08 (BRANCH-NEGATIVE L276-L282), proof step: if the side fields have the same
one-sided derivative at a point and agree on the interface, their piecewise union has that full
derivative. -/
theorem bn08_glue_fderiv_at_of_sides {x₀ : ℝ} {left right : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {F' : ℝ × ℝ →L[ℝ] ℝ}
    (hp : p.2 = x₀)
    (hmatch : ∀ y, left (y, x₀) = right (y, x₀))
    (hleft : HasFDerivWithinAt left F' {q | q.2 ≤ x₀} p)
    (hright : HasFDerivWithinAt right F' {q | x₀ ≤ q.2} p) :
    HasFDerivAt (bn08Glue x₀ left right) F' p := by
  have hEqL : EqOn (bn08Glue x₀ left right) left {q | q.2 ≤ x₀} := by
    intro q hq
    change q.2 ≤ x₀ at hq
    simp [bn08Glue, hq]
  have hEqR : EqOn (bn08Glue x₀ left right) right {q | x₀ ≤ q.2} := by
    intro q hq
    change x₀ ≤ q.2 at hq
    by_cases heq : q.2 = x₀
    · have hq' : q = (q.1, x₀) := by ext <;> simp [heq]
      rw [hq']
      simp [bn08Glue, hmatch q.1]
    · have hlt : x₀ < q.2 := lt_of_le_of_ne hq (Ne.symm heq)
      simp [bn08Glue, not_le.mpr hlt]
  exact bn08_glue_fderiv_at (hleft.congr' hEqL (by simp [hp]))
    (hright.congr' hEqR (by simp [hp]))

/-- Graph node BN-08 (BRANCH-NEGATIVE L276-L282), proof step: a scalar component that is
`C^k` on each closed side of an interface and whose one-sided derivatives through order `k`
agree at the interface is `C^k` on the union. This is the componentwise pasting step. -/
theorem bn08_scalar_pasting_step {a ρ b : ℝ} (k : ℕ) {χ : ℝ → ℝ}
    (h₁ : ContDiffOn ℝ k χ (Set.Icc a ρ))
    (h₂ : ContDiffOn ℝ k χ (Set.Icc ρ b))
    (hm : ∀ j ≤ k,
      iteratedDerivWithin j χ (Set.Icc a ρ) ρ = iteratedDerivWithin j χ (Set.Icc ρ b) ρ) :
    ContDiffOn ℝ k χ (Set.Icc a b) :=
  CriticalCollapse.Paste1D.bpChi_paste1D k h₁ h₂ hm

/-- Graph node BN-08 (BRANCH-NEGATIVE L276-L282), proof step: after recentering the transverse
coordinate so the interface is `x=0`, B0-PASTE gives `C^k` regularity of the piecewise field
from one-sided `C^k` regularity and matching normal traces. -/
theorem bn08_piecewise_contDiffOn {I : Set ℝ} (hI : I.OrdConnected) (hInt : I.Nontrivial)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) (k : ℕ) {left right : ℝ × ℝ → ℝ}
    (hleft : ContDiffOn ℝ k left (I ×ˢ Set.Ioc a 0))
    (hright : ContDiffOn ℝ k right (I ×ˢ Set.Ico 0 b))
    (hmatch : ∀ y ∈ I, left (y, 0) = right (y, 0))
    (htr : ∀ j ≤ k, ∀ y ∈ I,
      (CriticalCollapse.partialV (I ×ˢ Set.Ioc a 0))^[j] left (y, 0) =
        (CriticalCollapse.partialV (I ×ˢ Set.Ico 0 b))^[j] right (y, 0)) :
    ContDiffOn ℝ k (bn08Glue 0 left right) (I ×ˢ Set.Ioo a b) := by
  have hEqL : EqOn (bn08Glue 0 left right) left (I ×ˢ Set.Ioc a 0) := by
    intro ⟨y, x⟩ hp
    simp [bn08Glue, hp.2.2]
  have hEqR : EqOn (bn08Glue 0 left right) right (I ×ˢ Set.Ico 0 b) := by
    intro ⟨y, x⟩ hp
    by_cases hx : x = 0
    · subst x
      simp [bn08Glue, hmatch y hp.1]
    · have hxpos : 0 < x := lt_of_le_of_ne hp.2.1 (Ne.symm hx)
      simp [bn08Glue, not_le.mpr hxpos]
  have hfs : ContDiffOn ℝ k (bn08Glue 0 left right) (I ×ˢ Set.Ioc a 0) :=
    hleft.congr hEqL
  have hft : ContDiffOn ℝ k (bn08Glue 0 left right) (I ×ˢ Set.Ico 0 b) :=
    hright.congr hEqR
  have hjets : ∀ j ≤ k, ∀ y ∈ I,
      (CriticalCollapse.partialV (I ×ˢ Set.Ioc a 0))^[j]
          (bn08Glue 0 left right) (y, 0) =
        (CriticalCollapse.partialV (I ×ˢ Set.Ico 0 b))^[j]
          (bn08Glue 0 left right) (y, 0) := by
    intro j hj y hy
    rw [CriticalCollapse.Calc.iterate_partialV_congr j hEqL ⟨hy, ha, le_rfl⟩,
      CriticalCollapse.Calc.iterate_partialV_congr j hEqR ⟨hy, le_rfl, hb⟩]
    exact htr j hj y hy
  exact CriticalCollapse.Calc.b0Paste_contDiffOn hI hInt k hfs hft hjets

end Ode3
end CriticalCollapse
