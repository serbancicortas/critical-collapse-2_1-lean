module

public import CriticalCollapse.Proofs.Bnc238.ZClass

/-!
# BNC09-00#corrector: `X_h = Σ(F_h)` on `Δ_{I′}`

The source sets `X_h(ρ,t) := X(ρ,t+h) = Σ(F_h)` on `Δ_{I′}`, `F_h := F(·+h)`,
`I′ := I ∩ (I − h)`. Here: the translate of a member of the GT-CT-14 solution class
`classUJ Λ F t₀ δ` is a member of `classUJ Λ F_h t₁ δ₁` for every `I₁ = [t₁, t₁+δ₁] ⊆ I` with
`I₁ + h ⊆ I`; with GT-CT-14 uniqueness (`GtCt14e.gtCt14`) this is `X_h = Σ(F_h)` on `Δ_{I₁}`.
The case `h = 0` is the restriction `X|_{Δ_{I₁}} = Σ(F|_{I₁})`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14

/-- Second-order within-domain partials commute with translation. -/
theorem pd2_shift {D D' : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) (hu' : UniqueDiffOn ℝ D')
    {a : ℝ × ℝ} (hmap : ∀ q ∈ D', q + a ∈ D) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
    (b₁ b₂ : Bool) {p : ℝ × ℝ} (hp : p ∈ D') :
    pd D' b₁ (pd D' b₂ (fun q => f (q + a))) p = pd D b₁ (pd D b₂ f) (p + a) := by
  have e : EqOn (pd D' b₂ (fun q => f (q + a))) (fun q => pd D b₂ f (q + a)) D' := fun q hq =>
    pd_shift hu' hmap (hf.differentiableOn two_ne_zero) b₂ hq
  rw [pd_congr b₁ e hp]
  have hf1 : ContDiffOn ℝ 1 (pd D b₂ f) D := pd_contDiffOn hu (n := 1) (by exact_mod_cast hf) b₂
  exact pd_shift hu' hmap (hf1.differentiableOn one_ne_zero) b₁ hp

/-- Graph node BNC09-00#corrector ("`X_h(ρ,t) := X(ρ,t+h) = Σ(F_h)` on
`Δ_{I′}`"): if `X` lies in the GT-CT-14 solution class for the datum `F` on `Δ_I`, then for every
`I₁ = [t₁, t₁+δ₁] ⊆ I` with `I₁ + h ⊆ I` the translate `X_h` lies in the solution class for the
datum `F_h = F(·+h)` on `Δ_{I₁}`. -/
theorem classUJ_tripleShift {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {X : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ) {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    tripleShift h X ∈ classUJ Λ (fun s => F (s + h)) t₁ δ₁ := by
  set D := deltaJ t₀ δ with hD
  set D' := deltaJ t₁ δ₁ with hD'
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hu' : UniqueDiffOn ℝ D' := uniqueDiffOn_deltaJ t₁ hδ₁
  obtain ⟨-, hmap⟩ := deltaJ_shift_subset hδ₁ hsub hsubh
  obtain ⟨hr, hω, hφ, hpos, hw1, hw2, hw3, hc⟩ := id hX
  set a : ℝ × ℝ := ((0 : ℝ), h) with ha
  have hT : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ => q + a) D' :=
    (contDiff_id.add contDiff_const).contDiffOn
  have hr2 : ContDiffOn ℝ 2 X.1 D := hr.of_le (by norm_num)
  have dU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ p ∈ D',
      partialU D' (fun q => f (q + a)) p = partialU D f (p + a) := fun hf p hp =>
    pd_shift hu' hmap (hf.differentiableOn two_ne_zero) true hp
  have dV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ p ∈ D',
      partialV D' (fun q => f (q + a)) p = partialV D f (p + a) := fun hf p hp =>
    pd_shift hu' hmap (hf.differentiableOn two_ne_zero) false hp
  have dUU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ p ∈ D',
      partialU D' (partialU D' (fun q => f (q + a))) p = partialU D (partialU D f) (p + a) :=
    fun hf p hp => pd2_shift hu hu' hmap hf true true hp
  have dVV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f D → ∀ p ∈ D',
      partialV D' (partialV D' (fun q => f (q + a))) p = partialV D (partialV D f) (p + a) :=
    fun hf p hp => pd2_shift hu hu' hmap hf false false hp
  have hfst : ∀ p : ℝ × ℝ, (p + a).1 = p.1 := fun p => by simp [ha]
  have hgam : ∀ p ∈ D' \ centreGamma, p + a ∈ D \ centreGamma := fun p hp =>
    ⟨hmap p hp.1, fun h' => hp.2 (by
      have : (p + a).1 = 0 := h'
      rw [hfst] at this; exact this)⟩
  refine ⟨hr.comp (hT.of_le le_top) (fun q hq => hmap q hq),
    hω.comp (hT.of_le le_top) (fun q hq => hmap q hq),
    hφ.comp (hT.of_le le_top) (fun q hq => hmap q hq), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hpos _ (hgam p hp)
  · intro p hp
    have e := hw1 _ (hgam p hp)
    change partialU D' (partialU D' (fun q => X.2.2 (q + a))) p -
        partialV D' (partialV D' (fun q => X.2.2 (q + a))) p +
        (partialU D' (fun q => X.1 (q + a)) p / X.1 (p + a)) *
          partialU D' (fun q => X.2.2 (q + a)) p =
      (partialV D' (fun q => X.1 (q + a)) p / X.1 (p + a)) *
          partialV D' (fun q => X.2.2 (q + a)) p
    rw [dUU hφ p hp.1, dVV hφ p hp.1, dU hr2 p hp.1, dU hφ p hp.1, dV hr2 p hp.1,
      dV hφ p hp.1]
    exact e
  · intro p hp
    have e := hw2 _ (hmap p hp)
    change partialU D' (partialU D' (fun q => X.1 (q + a))) p -
        partialV D' (partialV D' (fun q => X.1 (q + a))) p =
      2 * |Λ| * Real.exp (X.2.1 (p + a)) * X.1 (p + a)
    rw [dUU hr2 p hp, dVV hr2 p hp]
    exact e
  · intro p hp
    have e := hw3 _ (hmap p hp)
    change partialU D' (partialU D' (fun q => X.2.1 (q + a))) p -
        partialV D' (partialV D' (fun q => X.2.1 (q + a))) p =
      partialV D' (fun q => X.2.2 (q + a)) p ^ 2 - partialU D' (fun q => X.2.2 (q + a)) p ^ 2 +
        2 * |Λ| * Real.exp (X.2.1 (p + a))
    rw [dUU hω p hp, dVV hω p hp, dU hφ p hp, dV hφ p hp]
    exact e
  · intro p hp
    have hp' : p + a ∈ D ∩ centreGamma := ⟨hmap p hp.1, by
      have : p.1 = 0 := hp.2
      change (p + a).1 = 0
      rw [hfst]; exact this⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc _ hp'
    have hsnd : (p + a).2 = p.2 + h := by simp [ha]
    refine ⟨c1, ?_, c3, ?_, ?_, ?_⟩
    · change partialU D' (fun q => X.1 (q + a)) p = 1
      rw [dU hr2 p hp.1]; exact c2
    · change partialU D' (fun q => X.2.1 (q + a)) p = 0
      rw [dU hω p hp.1]; exact c4
    · change X.2.2 (p + a) = F (p.2 + h)
      rw [c5, hsnd]
    · change partialU D' (fun q => X.2.2 (q + a)) p = 0
      rw [dU hφ p hp.1]; exact c6

/-- with `h = 0`: the restriction of a solution-class member to a sub-triangle
`Δ_{I₁}`, `I₁ ⊆ I`, lies in the solution class for `F` on `Δ_{I₁}`. -/
theorem classUJ_restrict {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ} {X : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ) {t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ)) :
    X ∈ classUJ Λ F t₁ δ₁ := by
  have H := classUJ_tripleShift hδ hX (h := 0) hδ₁ hsub (fun x hx => by simpa using hsub hx)
  have e0 : ∀ f : ℝ × ℝ → ℝ, fieldShift 0 f = f := fun f => by
    funext p
    show f (p + ((0 : ℝ), (0 : ℝ))) = f p
    rw [Prod.mk_zero_zero, add_zero]
  have e1 : tripleShift 0 X = X := by simp only [tripleShift, e0]
  have e2 : (fun s => F (s + 0)) = F := funext fun s => by simp
  rw [e1, e2] at H
  exact H

end CriticalCollapse.Bnc238
