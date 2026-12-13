module

public import CriticalCollapse.Proofs.Loc4Tame157.Constants
public import CriticalCollapse.Proofs.LocBnc149.BallCore

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Loc4 Loc4Tame157 GtCt14

/-- Source radius-form recursion L_2=Mbar+1, L_j=max(L_(j-1),M_j)
. -/
noncomputable def radiusLSeq (M : ℝ) (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => M + 1
  | 1 => M + 1
  | 2 => M + 1
  | n + 3 => max (radiusLSeq M κ (n + 2)) (MStep κ (n + 3) (radiusLSeq M κ (n + 2)))

/-- Source radius-form M_j=2κ_j+2c_j L_(j-1)^(j+2)+(j+2)2^(j-3)κ_j²
. -/
noncomputable def radiusMSeq (M : ℝ) (κ : ℕ → ℝ) (j : ℕ) : ℝ := MStep κ j (radiusLSeq M κ (j - 1))

/-- Source radius-form δ_j=1/(2 b_j L_(j-1)). -/
noncomputable def radiusDeltaSeq (M : ℝ) (κ : ℕ → ℝ) (j : ℕ) : ℝ :=
  1 / (2 * (bConst j : ℝ) * radiusLSeq M κ (j - 1))

/-- Source minimum min(1,δ_3,...,δ_n); at n=m+1 this is the explicit
high-order part of the cutoff. -/
noncomputable def radiusExplicitUpTo (M : ℝ) (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n + 3 => min (radiusExplicitUpTo M κ (n + 2)) (radiusDeltaSeq M κ (n + 3))

/-- Source radius-form δ_(m)=min(1,δ_14(Mbar),(2Mbar)^(-1/2),δ_3,...,δ_(m+1))
. -/
noncomputable def radiusDeltaM (M : ℝ) (κ : ℕ → ℝ) (m : ℕ) : ℝ :=
  min (min 1 (min (delta14 M) ((2 * M) ^ (-(1 / 2 : ℝ))))) (radiusExplicitUpTo M κ (m + 1))

/-- Graph node LOC4-THM, clause D: the
radius recursion stays above its initial value. -/
theorem radiusLSeq_lower (M : ℝ) (κ : ℕ → ℝ) (j : ℕ) : M + 1 ≤ radiusLSeq M κ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | _ | n
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact (ih (n + 2) (by omega)).trans (le_max_left _ _)

/-- Graph node LOC4-THM, clause D: the
single recursion step increases in its nonnegative data and lower norm. -/
theorem radiusMStep_mono {κ₁ κ₂ : ℕ → ℝ} {j : ℕ} {L₁ L₂ : ℝ}
    (hκ0 : 0 ≤ κ₁ j) (hκ : κ₁ j ≤ κ₂ j) (hL0 : 0 ≤ L₁) (hL : L₁ ≤ L₂) :
    MStep κ₁ j L₁ ≤ MStep κ₂ j L₂ := by
  have hc := cConst_nonneg j
  unfold MStep
  gcongr

/-- Graph node LOC4-THM, clause D: L_n
is non-decreasing in Mbar and κ_3,...,κ_n, with exactly this finite constant scope. -/
theorem radiusLSeq_mono {N : ℕ} {M₁ M₂ : ℝ} {κ₁ κ₂ : ℕ → ℝ}
    (hM0 : 0 ≤ M₁) (hM : M₁ ≤ M₂)
    (hκ0 : ∀ j, 3 ≤ j → j ≤ N → 0 ≤ κ₁ j)
    (hκ : ∀ j, 3 ≤ j → j ≤ N → κ₁ j ≤ κ₂ j) :
    ∀ n ≤ N, radiusLSeq M₁ κ₁ n ≤ radiusLSeq M₂ κ₂ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | _ | n
    · change M₁ + 1 ≤ M₂ + 1; linarith
    · change M₁ + 1 ≤ M₂ + 1; linarith
    · change M₁ + 1 ≤ M₂ + 1; linarith
    · apply max_le_max (ih (n + 2) (by omega) (by omega))
      apply radiusMStep_mono (hκ0 _ (by omega) hn) (hκ _ (by omega) hn)
        (by linarith [radiusLSeq_lower M₁ κ₁ (n + 2)]) (ih (n + 2) (by omega) (by omega))

/-- Graph node LOC4-THM, clause D: the
explicit high-order minimum is non-increasing and 3L_m non-decreasing; κ_(m+1)
does not occur in either comparison premise. -/
theorem radiusConstants_mono {m : ℕ} {M₁ M₂ : ℝ} {κ₁ κ₂ : ℕ → ℝ}
    (hM0 : 0 ≤ M₁) (hM : M₁ ≤ M₂)
    (hκ0 : ∀ j, 3 ≤ j → j ≤ m → 0 ≤ κ₁ j)
    (hκ : ∀ j, 3 ≤ j → j ≤ m → κ₁ j ≤ κ₂ j) :
    radiusExplicitUpTo M₂ κ₂ (m + 1) ≤ radiusExplicitUpTo M₁ κ₁ (m + 1) ∧
      3 * radiusLSeq M₁ κ₁ m ≤ 3 * radiusLSeq M₂ κ₂ m := by
  have hL := radiusLSeq_mono hM0 hM hκ0 hκ
  have hd : ∀ j, 3 ≤ j → j ≤ m + 1 → radiusDeltaSeq M₂ κ₂ j ≤ radiusDeltaSeq M₁ κ₁ j := by
    intro j hj hjm
    unfold radiusDeltaSeq
    apply one_div_le_one_div_of_le
    · have hb := bConst_pos j
      have hl := radiusLSeq_lower M₁ κ₁ (j - 1)
      exact mul_pos (mul_pos (by norm_num) hb) (by linarith)
    · exact mul_le_mul_of_nonneg_left (hL (j - 1) (by omega)) (by positivity [bConst_pos j])
  have he : ∀ n ≤ m + 1, radiusExplicitUpTo M₂ κ₂ n ≤ radiusExplicitUpTo M₁ κ₁ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | _ | _ | n
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact min_le_min (ih (n + 2) (by omega) (by omega)) (hd (n + 3) (by omega) hn)
  exact ⟨he _ le_rfl, mul_le_mul_of_nonneg_left (hL m le_rfl) (by norm_num)⟩

/-- Graph node LOC4-THM, clause D: the
radius contribution (2Mbar)^(-1/2) is non-increasing for positive radius. -/
theorem radiusSqrt_antitone {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM : M₁ ≤ M₂) :
    (2 * M₂) ^ (-(1 / 2 : ℝ)) ≤ (2 * M₁) ^ (-(1 / 2 : ℝ)) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

/-- Graph node LOC4-THM: the radius recursion
agrees with the landed LOC4 constants at the canonical radius. -/
theorem radiusLSeq_eq (Λ : ℝ) (κ : ℕ → ℝ) :
    ∀ n, radiusLSeq (bigM Λ κ) κ n = LSeq Λ κ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · simp only [radiusLSeq, LSeq, ih (n + 2) (by omega)]

/-- Graph node LOC4-THM: the radius cutoff
agrees with the landed minimum at the canonical radius. -/
theorem radiusDeltaM_eq (Λ : ℝ) (κ : ℕ → ℝ) (m : ℕ) :
    radiusDeltaM (bigM Λ κ) κ m = deltaM delta14 Λ κ m := by
  have hd : ∀ j, radiusDeltaSeq (bigM Λ κ) κ j = deltaSeq Λ κ j := by
    intro j
    simp only [radiusDeltaSeq, deltaSeq, radiusLSeq_eq]
  have ht : ∀ n, min (delta2 delta14 Λ κ) (radiusExplicitUpTo (bigM Λ κ) κ n) = deltaUpTo delta14 Λ κ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | _ | n
      · exact min_eq_left ((min_le_left _ _))
      · exact min_eq_left ((min_le_left _ _))
      · exact min_eq_left ((min_le_left _ _))
      · simp only [radiusExplicitUpTo, deltaUpTo, ← min_assoc, ih (n + 2) (by omega), hd]
  exact ht (m + 1)

/-- Graph node LOC4-THM: the radius-form
cutoff is bounded by the minimal-radius cutoff. The comparison uses the already
proved explicit GT-CT-14 threshold, without adding a threshold monotonicity premise. -/
theorem radiusDeltaM_le {m : ℕ} {M₁ M₂ : ℝ} {κ : ℕ → ℝ}
    (hM₁ : 4 ≤ M₁) (hM : M₁ ≤ M₂) (hκ : ∀ j, 3 ≤ j → j ≤ m → 0 ≤ κ j) :
    radiusDeltaM M₂ κ m ≤ radiusDeltaM M₁ κ m := by
  apply min_le_min
  · apply min_le_min le_rfl
    exact min_le_min (LocBnc149.loc4Rad_thresholdAntitone hM₁ hM)
      (radiusSqrt_antitone (by linarith) hM)
  · exact (radiusConstants_mono (by linarith) hM hκ (fun _ _ _ => le_rfl)).1

/-- Graph node LOC4-THM, constant scope:
changing κ above order m preserves L_m, C_m and δ_(m), even though the
cutoff minimum contains δ_(m+1). -/
theorem radiusConstants_scope {m : ℕ} {M : ℝ} {κ₁ κ₂ : ℕ → ℝ}
    (hκ : ∀ j, 3 ≤ j → j ≤ m → κ₁ j = κ₂ j) :
    radiusLSeq M κ₁ m = radiusLSeq M κ₂ m ∧ radiusDeltaM M κ₁ m = radiusDeltaM M κ₂ m := by
  have hL : ∀ n ≤ m, radiusLSeq M κ₁ n = radiusLSeq M κ₂ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | _ | _ | n
      · rfl
      · rfl
      · rfl
      · simp only [radiusLSeq, MStep, ih (n + 2) (by omega) (by omega), hκ (n + 3) (by omega) hn]
  have he : ∀ n ≤ m + 1, radiusExplicitUpTo M κ₁ n = radiusExplicitUpTo M κ₂ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | _ | _ | n
      · rfl
      · rfl
      · rfl
      · simp only [radiusExplicitUpTo, radiusDeltaSeq, show n + 3 - 1 = n + 2 by omega,
          hL (n + 2) (by omega), ih (n + 2) (by omega) (by omega)]
  exact ⟨hL m le_rfl, by unfold radiusDeltaM; rw [he _ le_rfl]⟩

/-- Graph nodes LOC4-THM and LOC4-MAIN:
the radius-form cutoff and norm constant are strictly positive, before any data
or interval are chosen. -/
theorem radiusConstants_positive {M : ℝ} (hM : 4 ≤ M) (κ : ℕ → ℝ) (m : ℕ) :
    0 < radiusDeltaM M κ m ∧ 0 < 3 * radiusLSeq M κ m := by
  have hL : ∀ j, 0 < radiusLSeq M κ j := fun j => by linarith [radiusLSeq_lower M κ j]
  have hd : ∀ j, 0 < radiusDeltaSeq M κ j := by
    intro j
    unfold radiusDeltaSeq
    exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (bConst_pos j)) (hL _))
  have he : ∀ j, 0 < radiusExplicitUpTo M κ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j with _ | _ | _ | n
      · norm_num [radiusExplicitUpTo]
      · norm_num [radiusExplicitUpTo]
      · norm_num [radiusExplicitUpTo]
      · exact lt_min (ih (n + 2) (by omega)) (hd _)
  have h14 := (delta14_properties hM le_rfl).1
  have hMpos : 0 < M := by linarith
  constructor
  · unfold radiusDeltaM
    exact lt_min (lt_min (by norm_num) (lt_min h14 (by positivity))) (he _)
  · exact mul_pos (by norm_num) (hL m)

end CriticalCollapse.Loc4Thm171
