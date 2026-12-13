module

public import CriticalCollapse.Proofs.Loc4D3.WordCalculus

@[expose] public section

namespace CriticalCollapse.Loc4D3

open Set Abel Loc4 Loc4b _root_.CriticalCollapse.Inv

/-- Graph node LOC4-D: sharp characteristic-word
bounds. The F state contributes a source term on every other rho derivative;
the G state contributes one after the next rho derivative. -/
theorem charFG_wordBound {D : Set (ℝ × ℝ)} (hDD : D1Dom D) (n : ℕ) :
    ∀ {H : ℝ × ℝ → ℝ}, ContDiffOn ℝ n H D → ∀ {M₀ M₁ : ℝ},
      0 ≤ M₀ → 0 ≤ M₁ →
      (∀ k, k + 1 = n → ∀ d : Fin k → Fin 2, ∀ q ∈ D,
        |fieldPartial k D H q d| ≤ M₀) →
      (∀ d : Fin n → Fin 2, ∀ q ∈ D, |fieldPartial n D H q d| ≤ M₁) →
      ∀ d : Fin n → Fin 2, ∀ p ∈ D, 0 ≤ p.1 →
        |fieldPartial n D (charF H) p d| ≤
          2 * (((rhoCount d + 1) / 2 : ℕ) : ℝ) * M₀ + 2 * (p.1 * M₁) ∧
        |fieldPartial n D (charG H) p d| ≤
          2 * ((rhoCount d / 2 : ℕ) : ℝ) * M₀ + 2 * (p.1 * M₁) := by
  induction n with
  | zero =>
    intro H hH M₀ M₁ hM₀ hM₁ h0 h1 d p hp hρ
    have hh : ∀ q ∈ D, |H q| ≤ M₁ := by simpa [fieldPartial] using h1 Fin.elim0
    simpa [fieldPartial, rhoCount] using
      And.intro (abs_charF_le hDD hh hp hρ) (abs_charG_le hDD hh hp hρ)
  | succ n ih =>
    intro H hH M₀ M₁ hM₀ hM₁ h0 h1 d p hp hρ
    have hHn : ContDiffOn ℝ n H D := hH.of_le (by exact_mod_cast Nat.le_succ n)
    have hV : ContDiffOn ℝ n (partialV D H) D := contDiffOn_dirD (e := (0, 1)) hDD.udiff hH
    have h0V : ∀ k, k + 1 = n → ∀ e : Fin k → Fin 2, ∀ q ∈ D,
        |fieldPartial k D (partialV D H) q e| ≤ M₀ := by
      intro k hk e q hq
      rw [fieldPartial_partialV hDD.udiff (hH.of_le (by exact_mod_cast (by omega : k + 1 ≤ n + 1))) hq]
      exact h0 (k + 1) (by omega) (Fin.snoc e 1) q hq
    have h1V : ∀ e : Fin n → Fin 2, ∀ q ∈ D,
        |fieldPartial n D (partialV D H) q e| ≤ M₁ := by
      intro e q hq
      rw [fieldPartial_partialV hDD.udiff hH hq]
      exact h1 (Fin.snoc e 1) q hq
    have hb := ih hV hM₀ hM₁ h0V h1V (Fin.init d) p hp hρ
    have hh := h0 n rfl (Fin.init d) p hp
    have hFn := contDiffOn_charF hDD n hV
    have hGn := contDiffOn_charG hDD n hV
    rw [fieldPartial_succ_right hDD.udiff (contDiffOn_charF hDD (n + 1) hH) hp,
      fieldPartial_succ_right hDD.udiff (contDiffOn_charG hDD (n + 1) hH) hp]
    have hH1 : ContDiffOn ℝ 1 H D := hH.of_le (by exact_mod_cast (show 1 ≤ n + 1 by omega))
    by_cases hi : d (Fin.last n) = 0
    · have hcount : rhoCount d = rhoCount (Fin.init d) + 1 := by simp [rhoCount_succ, hi]
      simp only [coordDir, hi, ↓reduceIte]
      change |fieldPartial n D (partialU D (charF H)) p (Fin.init d)| ≤ _ ∧
        |fieldPartial n D (partialU D (charG H)) p (Fin.init d)| ≤ _
      rw [fieldPartial_congr_on (fun q hq => pU_charF hDD hH1 hq) n hp,
        fieldPartial_congr_on (fun q hq => pU_charG hDD hH1 hq) n hp,
        fieldPartial_add hDD.udiff (contDiffOn_const.mul hHn) hGn hp,
        fieldPartial_const_mul hDD.udiff hHn 2 hp]
      have hcF : (rhoCount d + 1) / 2 = rhoCount (Fin.init d) / 2 + 1 := by omega
      have hcG : rhoCount d / 2 = (rhoCount (Fin.init d) + 1) / 2 := by omega
      rw [hcF, hcG, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, hb.1⟩
      calc |2 * fieldPartial n D H p (Fin.init d) +
          fieldPartial n D (charG (partialV D H)) p (Fin.init d)|
          ≤ 2 * |fieldPartial n D H p (Fin.init d)| +
            |fieldPartial n D (charG (partialV D H)) p (Fin.init d)| := by
              simpa [abs_mul] using abs_add_le (2 * fieldPartial n D H p (Fin.init d))
                (fieldPartial n D (charG (partialV D H)) p (Fin.init d))
        _ ≤ _ := by linarith [hb.2]
    · have hcount : rhoCount d = rhoCount (Fin.init d) := by simp [rhoCount_succ, hi]
      simp only [coordDir, hi, ↓reduceIte]
      change |fieldPartial n D (partialV D (charF H)) p (Fin.init d)| ≤ _ ∧
        |fieldPartial n D (partialV D (charG H)) p (Fin.init d)| ≤ _
      rw [fieldPartial_congr_on (fun q hq => pV_charF hDD hH1 hq) n hp,
        fieldPartial_congr_on (fun q hq => pV_charG hDD hH1 hq) n hp, hcount]
      exact hb

/-- Graph node LOC4-D(b): every coordinate
word of order m has the sharp bound, with floor(a/2) for its rho count a. -/
theorem loc4D_allWordBound {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ (m - 1 : ℕ) H (sideTriangle t₀ δ))
    (d : Fin m → Fin 2) {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |fieldPartial m (sideTriangle t₀ δ) (sideD H) p d| ≤
      ((rhoCount d / 2 : ℕ) : ℝ) * fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H +
        p.1 * fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H := by
  cases m with
  | zero => omega
  | succ n =>
    have hsub : n + 1 - 2 = n - 1 := by omega
    simp only [Nat.add_sub_cancel, hsub] at hH ⊢
    let Δ := sideTriangle t₀ δ
    have hDD := d1Dom_sideTriangle t₀ hδ
    have hH1 : ContDiffOn ℝ 1 H Δ := hH.of_le (by exact_mod_cast (show 1 ≤ n by omega))
    have hreg : ContDiffOn ℝ (n + 1 : ℕ) (sideD H) Δ :=
      (Loc4b.loc4D_regularityAndWave hδ hm hH).1
    have heq : EqOn (sideD H) (solW H) Δ := fun q hq => sideD_eq_solW hH.continuousOn hq
    have hU : EqOn (partialU Δ (sideD H)) (fun q => 1 / 2 * charF H q) Δ :=
      fun q hq => (partialU_congr heq hq).trans (partialU_solW hDD hH1 hq)
    have hV : EqOn (partialV Δ (sideD H)) (fun q => 1 / 2 * charG H q) Δ :=
      fun q hq => (partialV_congr heq hq).trans (partialV_solW hDD hH1 hq)
    have hb := charFG_wordBound hDD n hH
      (fieldOrderNorm_nonneg (n - 1) Δ H) (fieldOrderNorm_nonneg n Δ H)
      (by
        intro k hk e q hq
        have hk' : k = n - 1 := by omega
        subst k
        exact abs_fieldPartial_le_orderNorm hDD.compact hDD.udiff
          (hH.of_le (by exact_mod_cast Nat.sub_le n 1)) hq e)
      (fun e q hq => abs_fieldPartial_le_orderNorm hDD.compact hDD.udiff hH hq e)
      (Fin.init d) p hp hp.1
    rw [fieldPartial_succ_right hDD.udiff hreg hp]
    by_cases hi : d (Fin.last n) = 0
    · have hc : rhoCount d = rhoCount (Fin.init d) + 1 := by simp [rhoCount_succ, hi]
      simp only [coordDir, hi, ↓reduceIte]
      change |fieldPartial n Δ (partialU Δ (sideD H)) p (Fin.init d)| ≤ _
      rw [fieldPartial_congr_on hU n hp,
        fieldPartial_const_mul hDD.udiff (contDiffOn_charF hDD n hH) (1 / 2) hp,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hc]
      linarith [hb.1]
    · have hc : rhoCount d = rhoCount (Fin.init d) := by simp [rhoCount_succ, hi]
      simp only [coordDir, hi, ↓reduceIte]
      change |fieldPartial n Δ (partialV Δ (sideD H)) p (Fin.init d)| ≤ _
      rw [fieldPartial_congr_on hV n hp,
        fieldPartial_const_mul hDD.udiff (contDiffOn_charG hDD n hH) (1 / 2) hp,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hc]
      linarith [hb.2]

/-- Graph node LOC4-D(c): the exact-order top
seminorm bound, under only the source regularity assumption. -/
theorem loc4D_topNorm {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {H : ℝ × ℝ → ℝ} (hH : ContDiffOn ℝ (m - 1 : ℕ) H (sideTriangle t₀ δ)) :
    fieldOrderNorm m (sideTriangle t₀ δ) (sideD H) ≤
      ((m / 2 : ℕ) : ℝ) * fieldOrderNorm (m - 2) (sideTriangle t₀ δ) H +
        (δ / 2) * fieldOrderNorm (m - 1) (sideTriangle t₀ δ) H := by
  have h0 := fieldOrderNorm_nonneg (m - 2) (sideTriangle t₀ δ) H
  have h1 := fieldOrderNorm_nonneg (m - 1) (sideTriangle t₀ δ) H
  apply Loc4D2.fieldOrderNorm_le_of_pointwise
  · positivity
  · intro d p hp
    refine (loc4D_allWordBound hδ hm hH d hp).trans ?_
    have hc : rhoCount d / 2 ≤ m / 2 := Nat.div_le_div_right (rhoCount_le d)
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h0)
      (mul_le_mul_of_nonneg_right hp.2.1 h1)

end CriticalCollapse.Loc4D3
