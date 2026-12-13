module

public import CriticalCollapse.Proofs.Smr207.Away

@[expose] public section

namespace CriticalCollapse.Smr207

open Set Loc4 GtCt14 Flat Loc4Thm171 SmallSet2.Unique CentreExt
open scoped ContDiff

/-- Graph node GG-SMR: for `Λ < 0`, `κ₂ ≥ max(1,‖F‖_{C²})`,
`Mbar ≥ 4(1+|Λ|+κ₂²)`, `F ∈ C^(m+1)(J)` with `m ≥ 2` and
`δ ≤ δ^{(2)}[Mbar] = min(1, δ₁₄(Mbar), (2 Mbar)^(-1/2))`, every member `X = (r, ω, φ)` of the
uniqueness class `𝒰_J` (by GG-UCR the unique element `Σ(F)`) lies in
`C^(m+1) × C^m × C^m` on the entire triangle `Δ_J`. The proof uses `κ_j := max(κ₂, ‖F‖_{C^j(J)})`
and `s_* := min(δ, δ_(m)[Mbar])`: GG-THMR near `Γ`, GG-GOU on the LOC4-RECT rectangles away from
`Γ`, and pointwise relative-neighbourhood pasting. -/
theorem ggSmr {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ κ₂ Mbar : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hκ₂ : max 1 (fC2Norm t₀ δ F) ≤ κ₂)
    (hM : 4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar)
    (_hδ2 : δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))))
    (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)))
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ) := by
  let κ : ℕ → ℝ := fun j => max κ₂ (flatIntervalCmNorm t₀ δ j F).toReal
  have hκ2 : κ 2 = κ₂ := max_eq_left (le_trans (le_max_right _ _) hκ₂)
  have h1κ : 1 ≤ κ₂ := le_trans (le_max_left _ _) hκ₂
  have hM4 : 4 ≤ Mbar := by nlinarith [abs_nonneg Λ, sq_nonneg κ₂]
  have hκmono : ∀ i j, 2 ≤ i → i ≤ j → j ≤ m + 1 → κ i ≤ κ j := by
    intro i j _ hij hj
    exact max_le_max le_rfl (intervalCkNorm_mono hδ (hF.of_le (by exact_mod_cast hj)) hij)
  have hκ : ∀ j, 2 ≤ j → j ≤ m + 1 → max 1 (flatIntervalCmNorm t₀ δ j F).toReal ≤ κ j := by
    intro j _ _
    exact max_le (le_trans h1κ (le_max_left _ _)) (le_max_right _ _)
  have hMκ : 4 * (1 + |Λ| + κ 2 ^ 2) ≤ Mbar := by rw [hκ2]; exact hM
  set sS : ℝ := min δ (radiusDeltaM Mbar κ m) with hsS
  have hpos : 0 < sS := lt_min hδ (radiusDeltaM_pos hM4 κ m)
  have hsδ : sS ≤ δ := min_le_left _ _
  have hsm : sS ≤ radiusDeltaM Mbar κ m := min_le_right _ _
  have hnear : ∀ q ∈ deltaJ t₀ δ, 2 * q.1 < sS → RegAt m t₀ δ X q := fun q hq hqs =>
    near_gamma_regAt hm hΛ hδ hpos hsδ hF hκmono hκ hMκ hsm hX hq hqs
  have hstage : ∀ n : ℕ, ∀ q ∈ deltaJ t₀ δ, 2 * q.1 ≤ 7 * sS / 8 + n * (sS / 8) →
      RegAt m t₀ δ X q := by
    intro n
    induction n with
    | zero =>
      intro q hq hqs
      exact hnear q hq (by simp at hqs; linarith)
    | succ n ih =>
      have := away_step hm hδ hpos hsδ (s := 7 * sS / 8 + n * (sS / 8))
        (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith) hX ih
      intro q hq hqs
      exact this q hq (by push_cast at hqs; linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge (8 * δ / sS)
  have hreg : ∀ q ∈ deltaJ t₀ δ, RegAt m t₀ δ X q := by
    intro q hq
    refine hstage n q hq ?_
    have h1 : 8 * δ / sS * sS = 8 * δ := by field_simp
    have h2 : 8 * δ ≤ n * sS := by nlinarith
    have : q.1 ≤ δ / 2 := hq.2.1
    nlinarith
  exact ⟨fun q hq => (hreg q hq).1, fun q hq => (hreg q hq).2.1, fun q hq => (hreg q hq).2.2⟩

/-- Graph node GG-SMR, `C^∞` clause: under the same
hypotheses, `F ∈ C^∞(J)` gives `Σ(F) ∈ C^∞(Δ_J)`; the threshold `δ^{(2)}[Mbar]` does not depend
on the order. -/
theorem ggSmr_smooth {Λ t₀ δ κ₂ Mbar : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hκ₂ : max 1 (fC2Norm t₀ δ F) ≤ κ₂)
    (hM : 4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar)
    (hδ2 : δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))))
    (hF : ContDiffOn ℝ ∞ F (Icc t₀ (t₀ + δ)))
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ ∞ X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ ∞ X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ ∞ X.2.2 (deltaJ t₀ δ) := by
  have key : ∀ n : ℕ, ContDiffOn ℝ n X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ n X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ n X.2.2 (deltaJ t₀ δ) := by
    intro n
    have hm : 2 ≤ max n 2 := le_max_right _ _
    obtain ⟨h1, h2, h3⟩ := ggSmr hm hΛ hδ hκ₂ hM hδ2
      (contDiffOn_infty.1 hF (max n 2 + 1)) hX
    have hn1 : (n : WithTop ℕ∞) ≤ ((max n 2 + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (by omega : n ≤ max n 2 + 1)
    have hn2 : (n : WithTop ℕ∞) ≤ ((max n 2 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (le_max_left n 2)
    exact ⟨h1.of_le hn1, h2.of_le hn2, h3.of_le hn2⟩
  exact ⟨contDiffOn_infty.2 fun n => (key n).1, contDiffOn_infty.2 fun n => (key n).2.1,
    contDiffOn_infty.2 fun n => (key n).2.2⟩

/-- Graph node GG-SMR, with the GG-UCR existence and uniqueness of `Σ(F)`: under exactly the node hypotheses, the uniqueness class `𝒰_J` has a unique
element `Σ(F)` (any two members agree on `Δ_J`) and `Σ(F) ∈ C^(m+1) × C^m × C^m(Δ_J)`. -/
theorem ggSmr_sigma {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ κ₂ Mbar : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hκ₂ : max 1 (fC2Norm t₀ δ F) ≤ κ₂)
    (hM : 4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar)
    (hδ2 : δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))))
    (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ))) :
    ∃ Sg : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), Sg ∈ classUJ Λ F t₀ δ ∧
      (∀ X ∈ classUJ Λ F t₀ δ, EqOn X.1 Sg.1 (deltaJ t₀ δ) ∧ EqOn X.2.1 Sg.2.1 (deltaJ t₀ δ) ∧
        EqOn X.2.2 Sg.2.2 (deltaJ t₀ δ)) ∧
      ContDiffOn ℝ (m + 1 : ℕ) Sg.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m Sg.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m Sg.2.2 (deltaJ t₀ δ) := by
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := hF.of_le (by exact_mod_cast (by omega : 2 ≤ m + 1))
  have hMa : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar := by
    have h0 := fC2Norm_nonneg t₀ δ F
    have h1 : fC2Norm t₀ δ F ≤ κ₂ := le_trans (le_max_right _ _) hκ₂
    have : fC2Norm t₀ δ F ^ 2 ≤ κ₂ ^ 2 := by gcongr
    linarith
  have hδM : δ ≤ delta14 Mbar := le_trans hδ2 (le_trans (min_le_right _ _) (min_le_left _ _))
  obtain ⟨⟨Sg, -, -, hSg, hU⟩, -⟩ := Uc196.ggUcr hΛ hδ hF2 Mbar hMa hδM
  exact ⟨Sg, hSg, hU, ggSmr hm hΛ hδ hκ₂ hM hδ2 hF hSg⟩

/-- Graph node GG-SMR, `C^∞` clause with the GG-UCR existence and uniqueness of `Σ(F)`. -/
theorem ggSmr_sigma_smooth {Λ t₀ δ κ₂ Mbar : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hκ₂ : max 1 (fC2Norm t₀ δ F) ≤ κ₂)
    (hM : 4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar)
    (hδ2 : δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))))
    (hF : ContDiffOn ℝ ∞ F (Icc t₀ (t₀ + δ))) :
    ∃ Sg : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ), Sg ∈ classUJ Λ F t₀ δ ∧
      (∀ X ∈ classUJ Λ F t₀ δ, EqOn X.1 Sg.1 (deltaJ t₀ δ) ∧ EqOn X.2.1 Sg.2.1 (deltaJ t₀ δ) ∧
        EqOn X.2.2 Sg.2.2 (deltaJ t₀ δ)) ∧
      ContDiffOn ℝ ∞ Sg.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ ∞ Sg.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ ∞ Sg.2.2 (deltaJ t₀ δ) := by
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := (contDiffOn_infty.1 hF 2)
  have hMa : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar := by
    have h0 := fC2Norm_nonneg t₀ δ F
    have h1 : fC2Norm t₀ δ F ≤ κ₂ := le_trans (le_max_right _ _) hκ₂
    have : fC2Norm t₀ δ F ^ 2 ≤ κ₂ ^ 2 := by gcongr
    linarith
  have hδM : δ ≤ delta14 Mbar := le_trans hδ2 (le_trans (min_le_right _ _) (min_le_left _ _))
  obtain ⟨⟨Sg, -, -, hSg, hU⟩, -⟩ := Uc196.ggUcr hΛ hδ hF2 Mbar hMa hδM
  exact ⟨Sg, hSg, hU, ggSmr_smooth hΛ hδ hκ₂ hM hδ2 hF hSg⟩

end CriticalCollapse.Smr207
