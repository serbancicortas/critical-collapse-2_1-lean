module

public import CriticalCollapse.Proofs.Loc4Tame157.Combinatorics

@[expose] public section
namespace CriticalCollapse.Loc4Tame157
open Set Loc4

/-- Graph node LOC4-INV#constants: the landed constants
and starting iterate satisfy all defining formulas, stated directly in source order. -/
theorem loc4Inv_constants (δ₁₄ : ℝ → ℝ) (Λ : ℝ) (κ : ℕ → ℝ) (F : ℝ → ℝ) (t₀ δ : ℝ) :
    bigM Λ κ = 4 * (1 + |Λ| + κ 2 ^ 2) ∧
    LSeq Λ κ 2 = bigM Λ κ + 1 ∧
    delta2 δ₁₄ Λ κ = min 1 (min (δ₁₄ (bigM Λ κ)) ((2 * bigM Λ κ) ^ (-(1 / 2 : ℝ)))) ∧
    (∀ j, 3 ≤ j → MSeq Λ κ j = 2 * κ j + 2 * (cConst j : ℝ) * LSeq Λ κ (j - 1) ^ (j + 2) +
      (j + 2) * 2 ^ (j - 3) * κ j ^ 2) ∧
    (∀ j, 3 ≤ j → LSeq Λ κ j = max (LSeq Λ κ (j - 1)) (MSeq Λ κ j)) ∧
    (∀ j, 3 ≤ j → deltaSeq Λ κ j = 1 / (2 * (bConst j : ℝ) * LSeq Λ κ (j - 1))) ∧
    (∀ m, 2 ≤ m → deltaM δ₁₄ Λ κ m = min (deltaUpTo δ₁₄ Λ κ m) (deltaSeq Λ κ (m + 1))) ∧
    (∀ m, CM Λ κ m = 3 * LSeq Λ κ m) ∧
    X0 Λ F t₀ δ = (fun p => p.1 + |Λ| * p.1 ^ 3 / 3,
      opD (fun p => opA (derivWithin F (Icc t₀ (t₀ + δ))) p ^ 2 + 2 * |Λ|), opA F) := by
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, ?_, fun _ _ => rfl, ?_, fun _ => rfl, rfl⟩
  · intro j hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 3 := ⟨j - 3, by omega⟩
    simp only [LSeq, MSeq, show n + 3 - 1 = n + 2 by omega]
  · intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rfl

/-- Graph node LOC4-INV#constants: the L_j
sequence increases and stays at least L_2 ≥ 5. -/
theorem loc4Inv_LSeq_bounds (Λ : ℝ) (κ : ℕ → ℝ) :
    Monotone (LSeq Λ κ) ∧ ∀ j, 5 ≤ LSeq Λ κ j := by
  have hstep : ∀ j, LSeq Λ κ j ≤ LSeq Λ κ (j + 1) := by
    intro j
    rcases j with _ | _ | j
    · exact le_rfl
    · exact le_rfl
    · exact le_max_left _ _
  have hmono := monotone_nat_of_le_succ hstep
  refine ⟨hmono, fun j => ?_⟩
  have hb : 5 ≤ LSeq Λ κ 0 := by
    simp only [LSeq, L2, bigM]
    nlinarith [abs_nonneg Λ, sq_nonneg (κ 2)]
  exact hb.trans (hmono (Nat.zero_le j))

/-- Graph node LOC4-INV#constants: the cutoff
sequence is positive whenever the inherited GT-CT-14 threshold is positive. -/
theorem loc4Inv_cutoffs_positive {δ₁₄ : ℝ → ℝ} {Λ : ℝ} {κ : ℕ → ℝ}
    (h14 : 0 < δ₁₄ (bigM Λ κ)) :
    (∀ j, 0 < deltaSeq Λ κ j) ∧ (∀ j, 0 < deltaUpTo δ₁₄ Λ κ j) ∧
      ∀ m, 0 < deltaM δ₁₄ Λ κ m := by
  have hL : ∀ j, 0 < LSeq Λ κ j := fun j => lt_of_lt_of_le (by norm_num) ((loc4Inv_LSeq_bounds Λ κ).2 j)
  have hd : ∀ j, 0 < deltaSeq Λ κ j := by
    intro j
    unfold deltaSeq
    exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (bConst_pos j)) (hL _))
  have hb : 0 < delta2 δ₁₄ Λ κ := by
    unfold delta2
    refine lt_min (by norm_num) (lt_min h14 ?_)
    have hm : 0 < bigM Λ κ := by unfold bigM; positivity
    positivity
  have hseq : ∀ j, 0 < deltaUpTo δ₁₄ Λ κ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j with _ | _ | _ | j
      · exact hb
      · exact hb
      · exact hb
      · exact lt_min (ih (j + 2) (by omega)) (hd _)
  exact ⟨hd, hseq, fun m => hseq (m + 1)⟩

/-- Graph node LOC4-INV#constants, constant scope:
L_n uses only |Λ| and κ_2,...,κ_n. -/
theorem loc4Inv_LSeq_scope {N : ℕ} (hN : 2 ≤ N) {Λ₁ Λ₂ : ℝ} {κ₁ κ₂ : ℕ → ℝ}
    (hΛ : |Λ₁| = |Λ₂|) (hκ : ∀ i, 2 ≤ i → i ≤ N → κ₁ i = κ₂ i) :
    ∀ n ≤ N, LSeq Λ₁ κ₁ n = LSeq Λ₂ κ₂ n := by
  have hκ2 := hκ 2 le_rfl hN
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | _ | n
    · simp only [LSeq, L2, bigM, hΛ, hκ2]
    · simp only [LSeq, L2, bigM, hΛ, hκ2]
    · simp only [LSeq, L2, bigM, hΛ, hκ2]
    · have hp := ih (n + 2) (by omega) (by omega)
      simp only [LSeq, MStep, hp, hκ (n + 3) (by omega) hn]

/-- Graph node LOC4-INV#constants, constant scope:
δ_(m), L_m and C_(m) use only |Λ| and κ_2,...,κ_m. In particular,
the δ_(m) minimum contains the single-order cutoff δ_{m+1} but never needs κ_(m+1). -/
theorem loc4Inv_constantScope {m : ℕ} (hm : 2 ≤ m) {δ₁₄ : ℝ → ℝ}
    {Λ₁ Λ₂ : ℝ} {κ₁ κ₂ : ℕ → ℝ} (hΛ : |Λ₁| = |Λ₂|)
    (hκ : ∀ i, 2 ≤ i → i ≤ m → κ₁ i = κ₂ i) :
    bigM Λ₁ κ₁ = bigM Λ₂ κ₂ ∧ LSeq Λ₁ κ₁ m = LSeq Λ₂ κ₂ m ∧
      deltaM δ₁₄ Λ₁ κ₁ m = deltaM δ₁₄ Λ₂ κ₂ m ∧ CM Λ₁ κ₁ m = CM Λ₂ κ₂ m := by
  have hM : bigM Λ₁ κ₁ = bigM Λ₂ κ₂ := by simp only [bigM, hΛ, hκ 2 le_rfl hm]
  have hLs := loc4Inv_LSeq_scope hm hΛ hκ
  have hd2 : delta2 δ₁₄ Λ₁ κ₁ = delta2 δ₁₄ Λ₂ κ₂ := by simp only [delta2, hM]
  have hds : ∀ n ≤ m + 1, deltaUpTo δ₁₄ Λ₁ κ₁ n = deltaUpTo δ₁₄ Λ₂ κ₂ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | _ | _ | n
      · exact hd2
      · exact hd2
      · exact hd2
      · have hp := ih (n + 2) (by omega) (by omega)
        have hl := hLs (n + 2) (by omega)
        simp only [deltaUpTo, hp, deltaSeq, show n + 3 - 1 = n + 2 by omega, hl]
  exact ⟨hM, hLs m le_rfl, hds (m + 1) le_rfl, congrArg (3 * ·) (hLs m le_rfl)⟩

end CriticalCollapse.Loc4Tame157
