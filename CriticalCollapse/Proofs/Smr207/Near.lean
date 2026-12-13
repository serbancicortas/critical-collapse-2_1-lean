module

public import CriticalCollapse.Proofs.Smr207.RectRho
public import CriticalCollapse.Proofs.Smr207.Norms

@[expose] public section

namespace CriticalCollapse.Smr207

open Set Loc4 GtCt14 Flat Loc4Thm171 SmallSet2.Unique Metric

/-- GG-SMR step 1, near `Γ`: every point of `Δ_J` with
`ρ < s/2` (i.e. `v - u < s`), where `s ≤ min(δ, δ_(m)[Mbar])`, has a sub-triangle
`Δ_{J'}` of width `s` that is a relative neighbourhood of it in `Δ_J`; GG-THMR (through
`ggSmr_nearGamma`) gives the regularity on that sub-triangle. -/
theorem near_gamma_regAt {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ s Mbar : ℝ} {F : ℝ → ℝ} {κ : ℕ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hs : 0 < s) (hsδ : s ≤ δ)
    (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    (hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ m + 1 → κ i ≤ κ j)
    (hκ : ∀ j, 2 ≤ j → j ≤ m + 1 →
      max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j)
    (hM : 4 * (1 + |Λ| + κ 2 ^ 2) ≤ Mbar)
    (hsm : s ≤ radiusDeltaM Mbar κ m)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ)
    {q : ℝ × ℝ} (hq : q ∈ deltaJ t₀ δ) (hqs : 2 * q.1 < s) :
    RegAt m t₀ δ X q := by
  obtain ⟨hq0, hqδ, hql, hqr⟩ := hq
  set α : ℝ := min (max t₀ (q.2 - s / 2)) (t₀ + δ - s) with hαdef
  have ha1 : t₀ ≤ α := le_min (le_max_left _ _) (by linarith)
  have ha2 : α + s ≤ t₀ + δ := by have := min_le_right (max t₀ (q.2 - s / 2)) (t₀ + δ - s); linarith
  have ha3 : α = t₀ ∨ α ≤ q.2 - s / 2 := by
    have h : α ≤ max t₀ (q.2 - s / 2) := min_le_left _ _
    rcases le_max_iff.1 h with h | h
    · exact Or.inl (le_antisymm h ha1)
    · exact Or.inr h
  have ha4 : α + s = t₀ + δ ∨ q.2 + s / 2 ≤ α + s := by
    rcases min_choice (max t₀ (q.2 - s / 2)) (t₀ + δ - s) with h | h
    · right
      have : q.2 - s / 2 ≤ α := by rw [hαdef, h]; exact le_max_right _ _
      linarith
    · left; rw [hαdef, h]; ring
  have hsub : deltaJ α s ⊆ deltaJ t₀ δ := by
    rintro p ⟨h1, h2, h3, h4⟩
    refine ⟨h1, by linarith, by linarith, by linarith⟩
  have hqin : q ∈ deltaJ α s := by
    refine ⟨hq0, by linarith, ?_, ?_⟩
    · rcases ha3 with h | h <;> [rw [h]; skip] <;> linarith
    · rcases ha4 with h | h <;> linarith
  have hF' : ContDiffOn ℝ (m + 1 : ℕ) F (Icc α (α + s)) :=
    hF.mono (Icc_subset_Icc ha1 ha2)
  have hκ' : ∀ j, 2 ≤ j → j ≤ m + 1 →
      max 1 (flatIntervalCmNorm α s j F).toReal ≤ κ j := by
    intro j hj1 hj2
    have h1 := hκ j hj1 hj2
    refine max_le (le_trans (le_max_left _ _) h1) ?_
    refine le_trans ?_ (le_trans (le_max_right _ _) h1)
    exact subinterval_norm_le hδ hs (hF.of_le (by exact_mod_cast hj2)) ha1 ha2
  have hX' : X ∈ classUJ Λ F α s := gtCt14Uniqueness_restrictClass hδ hs hsub hX
  obtain ⟨h1, h2, h3⟩ := LocexU203.ggSmr_nearGamma hm hΛ hs hs le_rfl hF' hκmono hκ' hM hsm hX'
  have hnbhd : deltaJ α s ∈ nhdsWithin q (deltaJ t₀ δ) := by
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨(s - 2 * q.1) / 4, by linarith, ?_⟩
    rintro q' ⟨hb, ⟨h1', h2', h3', h4'⟩⟩
    have hd := Metric.mem_ball.1 hb
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hd
    obtain ⟨⟨hd1, hd2⟩, ⟨hd3, hd4⟩⟩ := hd
    refine ⟨h1', by linarith, ?_, ?_⟩
    · rcases ha3 with h | h
      · rw [h]; exact h3'
      · linarith
    · rcases ha4 with h | h
      · have : α + s - q'.1 = t₀ + δ - q'.1 := by rw [h]
        linarith
      · linarith
  have hmono : deltaJ α s ∩ deltaJ t₀ δ ⊆ deltaJ α s := inter_subset_left
  have key : ∀ {n : ℕ} {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f (deltaJ α s) →
      ContDiffWithinAt ℝ n f (deltaJ t₀ δ) q := by
    intro n f hf
    have := (hf q hqin).mono (inter_subset_right : deltaJ t₀ δ ∩ deltaJ α s ⊆ deltaJ α s)
    exact (contDiffWithinAt_inter' hnbhd).1 this
  exact ⟨key h1, key h2, key h3⟩

end CriticalCollapse.Smr207
