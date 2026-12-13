module

public import CriticalCollapse.Proofs.Mgp282.StepA

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set Mg155 Cont180 BondiS210

/-- MASS-GAP L628: normalized time with the original incoming-generator
label v. Replacing v by its initial radius gives the source label r̃. -/
noncomputable def timeLabelMap (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) :
    ℝ × ℝ → ℝ × ℝ := fun p => (uB D r p.1, p.2)

/-- MASS-GAP L628: inverse time normalization, leaving the incoming label
fixed. Its domain is the image of the off-centre positive past set. -/
noncomputable def timeLabelInverse (D P : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) :
    ℝ × ℝ → ℝ × ℝ := fun p =>
      (Function.invFunOn (uB D r) {t : ℝ | (t,t) ∈ P} p.1, p.2)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628): time normalization
and its explicit inverse are C² bijections on the positive past set.
This constructs smooth dependence on the generator label from the landed
Bondi gauge, without assuming smooth dependence of an abstract ODE flow. -/
lemma timeLabel_regular {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (_hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) :
    let S := P \ centerLine
    let V := timeLabelMap D r '' S
    BijOn (timeLabelMap D r) S V ∧
    LeftInvOn (timeLabelInverse D P r) (timeLabelMap D r) S ∧
    RightInvOn (timeLabelInverse D P r) (timeLabelMap D r) V ∧
    MapsTo (timeLabelInverse D P r) V S ∧
    ContDiffOn ℝ 2 (timeLabelMap D r) S ∧
    ContDiffOn ℝ 2 (timeLabelInverse D P r) V := by
  dsimp only
  let I : Set ℝ := {t : ℝ | (t,t) ∈ P}
  have hI : ∀ s ∈ I, 0 ≤ s ∧ Icc 0 s ⊆ I := by
    intro s hs
    have hsT := h.2.1 (hP hs)
    refine ⟨hsT.1, fun t ht => ?_⟩
    exact hpast (s,s) hs (t,t) ⟨ht.1, le_rfl, ht.2.trans hsT.2.2⟩ ht.2 ht.2
  have hc := BondiGauge160.uB_integrand_contDiffOn h (fun t ht => hP ht : ∀ t ∈ I, (t,t) ∈ D)
  have hpos : ∀ t ∈ I, 0 < 2 * partialV D r (t,t) := fun t ht => by
    linarith [hv (t,t) ht]
  obtain ⟨-, hmono, hsm, hinv⟩ := BondiGauge160.integral_chart
    (g := uB D r) rfl hI hc hpos
  have hm : MapsTo Prod.fst (P \ centerLine) I := fun p hp => diagonal_mem h hP hpast hp.1
  have hl : LeftInvOn (timeLabelInverse D P r) (timeLabelMap D r) (P \ centerLine) := by
    intro p hp
    exact Prod.ext (hmono.injOn.leftInvOn_invFunOn (hm hp)) rfl
  have hb : BijOn (timeLabelMap D r) (P \ centerLine)
      (timeLabelMap D r '' (P \ centerLine)) := by
    refine ⟨mapsTo_image _ _, ?_, surjOn_image _ _⟩
    intro p hp q hq he
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    exact Prod.ext (hmono.injOn (hm hp) (hm hq) he1) he2
  have hback : MapsTo (timeLabelInverse D P r) (timeLabelMap D r '' (P \ centerLine))
      (P \ centerLine) := by
    rintro q ⟨p,hp,rfl⟩
    rw [hl hp]
    exact hp
  have hr : RightInvOn (timeLabelInverse D P r) (timeLabelMap D r)
      (timeLabelMap D r '' (P \ centerLine)) := by
    rintro q ⟨p,hp,rfl⟩
    rw [hl hp]
  have hk : (2 : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by
    have := h.2.2.2.2.2.1.1
    exact_mod_cast (show 2 ≤ k + 1 by omega)
  refine ⟨hb, hl, hr, hback, ?_, ?_⟩
  · exact ((hsm.of_le hk).comp contDiffOn_fst hm).prodMk contDiffOn_snd
  · apply ((hinv.of_le hk).comp contDiffOn_fst ?_).prodMk contDiffOn_snd
    rintro q ⟨p,hp,rfl⟩
    exact mem_image_of_mem _ (hm hp)

/-- Graph node MG-PSI-REG#stepE (MASS-GAP L628): normalization of time
preserves unique within-domain derivatives, including at source edges. -/
lemma timeLabel_uniqueDiffOn {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    UniqueDiffOn ℝ (timeLabelMap D r '' (P \ centerLine)) := by
  obtain ⟨-, -, -, -, hcd, -, -⟩ := bondi_ctx hΛ h hSU hP hpast hv
  let S := P \ centerLine
  let A := fun p => ((bondiC D r p) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hm : MapsTo Prod.fst S {t : ℝ | (t,t) ∈ P} :=
    fun p hp => diagonal_mem h hP hpast hp.1
  have hd : ∀ p ∈ S, HasFDerivWithinAt (timeLabelMap D r) (A p) S p := by
    intro p hp
    exact ((hcd p hp).1.comp_hasFDerivWithinAt p
      (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := S)) hm).prodMk
        (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := p) (s := S))
  apply hSU.image hd
  intro p hp
  apply Function.Surjective.denseRange
  rintro ⟨x,y⟩
  refine ⟨(x / bondiC D r p,y), ?_⟩
  apply Prod.ext
  · change bondiC D r p * (x / bondiC D r p) = x
    exact mul_div_cancel₀ x (hcd p hp).2.ne'
  · rfl

end CriticalCollapse.Mgp282
