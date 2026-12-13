module

public import CriticalCollapse.Proofs.Bnc238.Gamma

/-!
# BNC09-00#corrector: `Z_h ∈ 𝒱`
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14

/-- Sub-triangles and their `t`-translates: for `I₁ = [t₁, t₁+δ₁] ⊆ I` with `I₁ + h ⊆ I`,
`Δ_{I₁} ⊆ Δ_I` and `Δ_{I₁} + (0, h) ⊆ Δ_I X_h` on `Δ_{I′}`). -/
theorem deltaJ_shift_subset {t₀ δ t₁ δ₁ h : ℝ} (hδ₁ : 0 < δ₁)
    (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    deltaJ t₁ δ₁ ⊆ deltaJ t₀ δ ∧ ∀ q ∈ deltaJ t₁ δ₁, q + ((0 : ℝ), h) ∈ deltaJ t₀ δ := by
  refine ⟨ReadyC178.deltaJ_mono hsub hδ₁.le, ?_⟩
  have hs : deltaJ (t₁ + h) δ₁ ⊆ deltaJ t₀ δ := by
    refine ReadyC178.deltaJ_mono (fun x hx => ?_) hδ₁.le
    have := hsubh (x - h) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa using this
  rintro ⟨ρ, s⟩ ⟨h1, h2, h3, h4⟩
  apply hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h1
  · simpa using h2
  · simp only [Prod.mk_add_mk, add_zero] at h3 ⊢; linarith
  · simp only [Prod.mk_add_mk, add_zero] at h4 ⊢; linarith

/-- Graph node BNC09-00#corrector ("Corrector": `Z_h ∈ 𝒱`): let
`F ∈ C³(I)`, `I = [t₀, t₀+δ]`, `X = (r, ω, φ)` the GT-CT-14 solution with trace `F` (a member of
`classUJ Λ F t₀ δ`), and `Y ∈ 𝔅′ = (0, 0, A[F′]) + 𝒱 ∩ (C³ × C² × C²)`. For every interval
`I₁ ⊆ I` with `I₁ + h ⊆ I` (e.g. `I′ = I ∩ (I − h)`), the corrector
`Z_h = D_h − Y − (0, 0, A[G_h])` lies in the class `𝒱` on `Δ_{I₁}`: its r-component vanishes to
order 2 on `Γ`, its ω-component has value and first derivatives `0`, and its φ-component has
value `0` and `∂_ρ`-value `0`. -/
theorem bnc0900Corrector_Zh_classV {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hY : Y ∈ bnc0900BPrime t₀ δ F) {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    bnc0900Zh t₀ δ F h X Y ∈ LocBnc149.bnc0900ClassV (deltaJ t₁ δ₁) := by
  set D := deltaJ t₀ δ with hD
  set D' := deltaJ t₁ δ₁ with hD'
  set I := Icc t₀ (t₀ + δ) with hI
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hu' : UniqueDiffOn ℝ D' := uniqueDiffOn_deltaJ t₁ hδ₁
  obtain ⟨hDsub, hmap⟩ := deltaJ_shift_subset hδ₁ hsub hsubh
  have huI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  -- regularity
  obtain ⟨hr, hω, hφ, -⟩ := id hX
  have hF' : ContDiffOn ℝ 2 (derivWithin F I) I := hF.derivWithin huI (by norm_num)
  have hA' := centreA_props hδ hF'
  obtain ⟨⟨hY1, hY2, hY3⟩, hYV1, hYV2, hYV3⟩ := hY
  have hYφ : ContDiffOn ℝ 2 Y.2.2 D :=
    (hY3.add hA'.1).congr (fun p _ => (sub_add_cancel _ _).symm)
  have hr2 : ContDiffOn ℝ 2 X.1 D := hr.of_le (by norm_num)
  have hY12 : ContDiffOn ℝ 2 Y.1 D := hY1.of_le (by norm_num)
  have hG := bnc0900Gh_contDiffOn hδ hF hsub hsubh
  have hAG := centreA_props hδ₁ hG
  -- Γ-jets
  have jets := fun s (hs : s ∈ I) => classUJ_gamma_jets hδ hX hs
  have hpt : ∀ t : ℝ, ((0 : ℝ), t) + ((0 : ℝ), h) = ((0 : ℝ), t + h) := fun t => by simp
  -- first-order r-jets of X at Γ points: all of the form `if b then 1 else 0`
  have rX1 : ∀ s ∈ I, ∀ b : Bool, pd D b X.1 (0, s) = if b then 1 else 0 := by
    intro s hs b
    have J := (jets s hs).1
    cases b
    · simpa [pd] using J.2.2.1
    · simpa [pd] using J.2.1
  have rX2 : ∀ s ∈ I, ∀ b₁ b₂ : Bool, pd D b₁ (pd D b₂ X.1) (0, s) = 0 := by
    intro s hs b₁ b₂
    have J := (jets s hs).1
    cases b₁ <;> cases b₂
    · simpa [pd] using J.2.2.2.2.2.2
    · simpa [pd] using J.2.2.2.2.2.1
    · simpa [pd] using J.2.2.2.2.1
    · simpa [pd] using J.2.2.2.1
  have ωX1 : ∀ s ∈ I, ∀ b : Bool, pd D b X.2.1 (0, s) = 0 := by
    intro s hs b
    have J := (jets s hs).2.1
    cases b
    · simpa [pd] using J.2.2
    · simpa [pd] using J.2.1
  refine ⟨?_, ?_, ?_⟩
  · -- radius component
    intro t ht
    have htI : t ∈ I := hsub (gamma_of_mem_deltaJ ht)
    have hthI : t + h ∈ I := hsubh t (gamma_of_mem_deltaJ ht)
    obtain ⟨y0, yU, yV, yUU, yUV, yVU, yVV⟩ := hYV1 t (mem_deltaJ_gamma hδ htI)
    have yY1 : ∀ b : Bool, pd D b Y.1 (0, t) = 0 := by
      intro b; cases b
      · simpa [pd] using yV
      · simpa [pd] using yU
    have yY2 : ∀ b₁ b₂ : Bool, pd D b₁ (pd D b₂ Y.1) (0, t) = 0 := by
      intro b₁ b₂; cases b₁ <;> cases b₂
      · simpa [pd] using yVV
      · simpa [pd] using yVU
      · simpa [pd] using yUV
      · simpa [pd] using yUU
    have e : (bnc0900Zh t₀ δ F h X Y).1 =
        fun q => (X.1 (q + ((0 : ℝ), h)) - X.1 q) / h - Y.1 q := rfl
    have one : ∀ b : Bool, pd D' b (bnc0900Zh t₀ δ F h X Y).1 (0, t) = 0 := by
      intro b
      rw [e, pd_quot hDsub hu' hmap (hr.differentiableOn (by norm_num))
        (hY1.differentiableOn (by norm_num)) h b ht, hpt, rX1 _ hthI, rX1 _ htI, yY1]
      ring
    have two : ∀ b₁ b₂ : Bool,
        pd D' b₁ (pd D' b₂ (bnc0900Zh t₀ δ F h X Y).1) (0, t) = 0 := by
      intro b₁ b₂
      rw [e, pd2_quot hDsub hu hu' hmap hr2 hY12 h b₁ b₂ ht, hpt, rX2 _ hthI, rX2 _ htI, yY2]
      ring
    refine ⟨?_, one true, one false, two true true, two true false, two false true,
      two false false⟩
    rw [e]
    show (X.1 (((0 : ℝ), t) + ((0 : ℝ), h)) - X.1 (0, t)) / h - Y.1 (0, t) = 0
    rw [hpt, (jets _ hthI).1.1, (jets _ htI).1.1, y0]
    ring
  · -- lapse component
    intro t ht
    have htI : t ∈ I := hsub (gamma_of_mem_deltaJ ht)
    have hthI : t + h ∈ I := hsubh t (gamma_of_mem_deltaJ ht)
    obtain ⟨y0, yU, yV⟩ := hYV2 t (mem_deltaJ_gamma hδ htI)
    have yY1 : ∀ b : Bool, pd D b Y.2.1 (0, t) = 0 := by
      intro b; cases b
      · simpa [pd] using yV
      · simpa [pd] using yU
    have e : (bnc0900Zh t₀ δ F h X Y).2.1 =
        fun q => (X.2.1 (q + ((0 : ℝ), h)) - X.2.1 q) / h - Y.2.1 q := rfl
    have one : ∀ b : Bool, pd D' b (bnc0900Zh t₀ δ F h X Y).2.1 (0, t) = 0 := by
      intro b
      rw [e, pd_quot hDsub hu' hmap (hω.differentiableOn (by norm_num))
        (hY2.differentiableOn (by norm_num)) h b ht, hpt, ωX1 _ hthI, ωX1 _ htI, yY1]
      ring
    refine ⟨?_, one true, one false⟩
    rw [e]
    show (X.2.1 (((0 : ℝ), t) + ((0 : ℝ), h)) - X.2.1 (0, t)) / h - Y.2.1 (0, t) = 0
    rw [hpt, (jets _ hthI).2.1.1, (jets _ htI).2.1.1, y0]
    ring
  · -- scalar component
    intro t ht
    have htI' : t ∈ Icc t₁ (t₁ + δ₁) := gamma_of_mem_deltaJ ht
    have htI : t ∈ I := hsub htI'
    have hthI : t + h ∈ I := hsubh t htI'
    obtain ⟨y0, yU⟩ := hYV3 t (mem_deltaJ_gamma hδ htI)
    have hA'0 := hA'.2.1 t (mem_deltaJ_gamma hδ htI)
    have hAG0 := hAG.2.1 t ht
    -- `Y_φ = F′` and `∂_ρ Y_φ = 0` on `Γ`
    have yφ0 : Y.2.2 (0, t) = derivWithin F I t := by
      have : Y.2.2 (0, t) - centreA (derivWithin F I) (0, t) = 0 := y0
      rw [hA'0.1] at this; linarith
    have yφU : partialU D Y.2.2 (0, t) = 0 := by
      have hs := pd_sub hu true (hYφ.differentiableOn (by norm_num))
        (hA'.1.differentiableOn (by norm_num)) (mem_deltaJ_gamma hδ htI)
      have : pd D true (fun p => Y.2.2 p - centreA (derivWithin F I) p) (0, t) = 0 := yU
      rw [hs] at this
      have h2 : pd D true (centreA (derivWithin F I)) (0, t) = 0 := hA'0.2
      change pd D true Y.2.2 (0, t) = 0
      simp only at this
      linarith
    have φX1 : ∀ s ∈ I, pd D true X.2.2 (0, s) = 0 := fun s hs => (jets s hs).2.2.2
    have hd1 : DifferentiableOn ℝ (fun q => X.2.2 (q + ((0 : ℝ), h)) - X.2.2 q) D' :=
      ((hφ.differentiableOn (by norm_num)).comp (differentiableOn_id.add_const _)
        (fun q hq => hmap q hq)).sub ((hφ.differentiableOn (by norm_num)).mono hDsub)
    have hW : DifferentiableOn ℝ
        (fun q => (X.2.2 (q + ((0 : ℝ), h)) - X.2.2 q) / h - Y.2.2 q) D' :=
      have hd2 : DifferentiableOn ℝ (fun q => (X.2.2 (q + ((0 : ℝ), h)) - X.2.2 q) / h) D' := by
        simp_rw [div_eq_mul_inv]
        exact hd1.mul_const h⁻¹
      hd2.sub ((hYφ.differentiableOn (by norm_num)).mono hDsub)
    have e : (bnc0900Zh t₀ δ F h X Y).2.2 = fun q =>
        (fun q => (X.2.2 (q + ((0 : ℝ), h)) - X.2.2 q) / h - Y.2.2 q) q -
          centreA (bnc0900Gh t₀ δ F h) q := rfl
    refine ⟨?_, ?_⟩
    · rw [e]
      show (X.2.2 (((0 : ℝ), t) + ((0 : ℝ), h)) - X.2.2 (0, t)) / h - Y.2.2 (0, t) -
        centreA (bnc0900Gh t₀ δ F h) (0, t) = 0
      rw [hpt, (jets _ hthI).2.2.1, (jets _ htI).2.2.1, yφ0, hAG0.1]
      simp only [bnc0900Gh]
      ring
    · change pd D' true (bnc0900Zh t₀ δ F h X Y).2.2 (0, t) = 0
      rw [e, pd_sub hu' true hW (hAG.1.differentiableOn (by norm_num)) ht]
      beta_reduce
      rw [pd_quot hDsub hu' hmap (hφ.differentiableOn (by norm_num))
        (hYφ.differentiableOn (by norm_num)) h true ht, hpt, φX1 _ hthI, φX1 _ htI]
      have h3 : pd D' true (centreA (bnc0900Gh t₀ δ F h)) (0, t) = 0 := hAG0.2
      have h4 : pd D true Y.2.2 (0, t) = 0 := yφU
      rw [h3, h4]
      ring

end CriticalCollapse.Bnc238
