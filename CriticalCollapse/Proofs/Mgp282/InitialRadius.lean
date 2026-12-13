module

public import CriticalCollapse.Proofs.Mgp282.FlowSections

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 Cont180 BondiS210

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): on every closed
label interval below a source endpoint, initial radius is C² with positive
classical derivative and is exactly the initial value of the v-labelled flow. -/
lemma initialRadius_regular {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q)
    {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) {c : ℝ} (hc : p.1 < c) (hcv : c < p.2) :
    ContDiffOn ℝ 2 (fun v => r (0,v)) (Icc c p.2) ∧
      (∀ v ∈ Icc c p.2, HasDerivWithinAt (fun x => r (0,x)) (partialV D r (0,v)) (Icc c p.2) v) ∧
      (∀ v ∈ Icc c p.2, 0 < partialV D r (0,v)) ∧
      (∀ v ∈ Icc c p.2, straighteningRadius D P r (0,v) = r (0,v)) := by
  have hpT := h.2.1 (hP hp.1)
  have hrect := past_generator_rectangle h hP hpast hp hc hcv.le
  have hmap : MapsTo (fun v => ((0 : ℝ),v)) (Icc c p.2) (P \ centerLine) :=
    fun v hv => hrect ⟨⟨le_rfl,hpT.1⟩,hv⟩
  have hmapD : MapsTo (fun v => ((0 : ℝ),v)) (Icc c p.2) D := fun v hv => hP (hmap hv).1
  have hr2 : ContDiffOn ℝ 2 r D := h.2.2.2.2.2.1.2.2.2.1.of_le (by
    have := h.2.2.2.2.2.1.1
    exact_mod_cast (show 2 ≤ k + 1 by omega))
  refine ⟨hr2.comp (contDiffOn_const.prodMk contDiffOn_id) hmapD,?_,?_,?_⟩
  · intro v hv
    exact (dn_dr h.2.2.2.2.2.1 (hmapD hv)).hasFDerivWithinAt.comp_hasDerivWithinAt v
      ((hasDerivWithinAt_const v (Icc c p.2) (0 : ℝ)).prodMk (hasDerivWithinAt_id v (Icc c p.2))) hmapD
  · intro v hvI
    exact hv (0,v) (hmap hvI).1
  · intro v hvI
    have hz : uB D r 0 = 0 := by simp [uB]
    have he := (timeLabel_regular hΛ h hP hpast hv).2.1 (hmap hvI)
    have hT : timeLabelMap D r (0,v) = (0,v) := by simp [timeLabelMap,hz]
    rw [hT] at he
    change r (timeLabelInverse D P r (0,v)) = r (0,v)
    rw [he]

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628–629): on every closed
label interval below a source endpoint, initial radius is C² with positive
classical derivative and is exactly the initial value of the v-labelled flow. -/
lemma initialRadius_regular_at {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q)
    {p : ℝ × ℝ} (hp : p ∈ P \ centerLine) {c : ℝ} (hc : p.1 < c) (hcv : c < p.2) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc 0 p.1) :
    ContDiffOn ℝ 2 (fun v => r (u₀,v)) (Icc c p.2) ∧
      (∀ v ∈ Icc c p.2, HasDerivWithinAt (fun x => r (u₀,x)) (partialV D r (u₀,v)) (Icc c p.2) v) ∧
      (∀ v ∈ Icc c p.2, 0 < partialV D r (u₀,v)) ∧
      (∀ v ∈ Icc c p.2, straighteningRadius D P r (uB D r u₀,v) = r (u₀,v)) := by
  have hpT := h.2.1 (hP hp.1)
  have hrect := past_generator_rectangle h hP hpast hp hc hcv.le
  have hmap : MapsTo (fun v => (u₀,v)) (Icc c p.2) (P \ centerLine) :=
    fun v hv => hrect ⟨hu₀,hv⟩
  have hmapD : MapsTo (fun v => (u₀,v)) (Icc c p.2) D := fun v hv => hP (hmap hv).1
  have hr2 : ContDiffOn ℝ 2 r D := h.2.2.2.2.2.1.2.2.2.1.of_le (by
    have := h.2.2.2.2.2.1.1
    exact_mod_cast (show 2 ≤ k + 1 by omega))
  refine ⟨hr2.comp (contDiffOn_const.prodMk contDiffOn_id) hmapD,?_,?_,?_⟩
  · intro v hv
    exact (dn_dr h.2.2.2.2.2.1 (hmapD hv)).hasFDerivWithinAt.comp_hasDerivWithinAt v
      ((hasDerivWithinAt_const v (Icc c p.2) u₀).prodMk (hasDerivWithinAt_id v (Icc c p.2))) hmapD
  · intro v hvI
    exact hv (u₀,v) (hmap hvI).1
  · intro v hvI
    have he := (timeLabel_regular hΛ h hP hpast hv).2.1 (hmap hvI)
    have hT : timeLabelMap D r (u₀,v) = (uB D r u₀,v) := rfl
    rw [hT] at he
    change r (timeLabelInverse D P r (uB D r u₀,v)) = r (u₀,v)
    rw [he]

end CriticalCollapse.Mgp282
