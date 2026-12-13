module

public import CriticalCollapse.Proofs.Rho254.Ext3Data

/-!
# C3-CT-MAIN#rho-extension: Lemma REFL (the four-point reflection of a `C⁰` function)

Source: §2.5, Lemma REFL (L.282-L.304): for `d ∈ ℝ⁴` with
`Σ_j d_j = 1`, `D := Σ_j |d_j|`, and `q ∈ C⁰([0,ρ])`,
`T_d q := q` on `[0,ρ]`, `T_d q(ρ+s) := Σ_j d_j q(ρ − λ_j s)` for `s ∈ [0,ρ]`;
then `[T_d q]_(w,2ρ) ≤ 2^(2−α) D [q]_(w,ρ)`.  The weighted seminorm of order `0` of the frozen
carrier (`YClass.wSemi 0`, whose `iteratedDerivWithin 0` is the function itself) is used.
-/

@[expose] public section
namespace CriticalCollapse.Rho254
open Set YClass

/-- `T_d q q` on `(-∞,ρ]` and the four-point
reflection `Σ_j d_j q(ρ − λ_j (x−ρ))` beyond `ρ`. -/
noncomputable def reflExt (ρ : ℝ) (d : Fin 4 → ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ ρ then q x else ∑ j, d j * q (ρ - ext3Lam j * (x - ρ))

/-- The nodes satisfy `0 < λ_j ≤ 1/2`. -/
theorem ext3Lam_mem (j : Fin 4) : 0 < ext3Lam j ∧ ext3Lam j ≤ 1 / 2 := by
  fin_cases j <;> norm_num [ext3Lam]

/-- `T_d q = q` on `[0,ρ]`. -/
theorem reflExt_of_le {ρ x : ℝ} {d : Fin 4 → ℝ} {q : ℝ → ℝ} (hx : x ≤ ρ) :
    reflExt ρ d q x = q x := by
  simp only [reflExt, hx, ↓reduceIte]

/-- The common estimate of cases (2)-(4) of Lemma REFL: a weighted
sum of differences of `q` at points of `[ρ/2, ρ]` at mutual distance `≤ |x − y|`, with base
`x ≤ 2ρ`, is bounded by `2^(2−α) D [q]_(w,ρ) |x−y|^α` (Lemma FAR and `x^½ ≤ √2 ρ^½`). -/
theorem reflExt_sum_bound {α ρ x y : ℝ} {q : ℝ → ℝ} {d A B : Fin 4 → ℝ}
    (hα : 0 ≤ α) (hρ : 0 < ρ) (hb : BddAbove (wSet 0 α ρ q))
    (hx0 : 0 < x) (hx2 : x ≤ 2 * ρ)
    (hA : ∀ j, A j ∈ Icc (ρ / 2) ρ) (hB : ∀ j, B j ∈ Icc (ρ / 2) ρ)
    (hAB : ∀ j, |A j - B j| ≤ |x - y|) :
    x ^ (1 / 2 : ℝ) * |∑ j, d j * (q (A j) - q (B j))| ≤
      (2 : ℝ) ^ (2 - α) * (∑ j, |d j|) * wSemi 0 α ρ q * |x - y| ^ α := by
  set S := wSemi 0 α ρ q with hS
  have hS0 : 0 ≤ S := wSemi_nonneg
  have hpow : (2 : ℝ) ^ (2 - α) = Real.sqrt 2 * (2 : ℝ) ^ (3 / 2 - α) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
    congr 1; ring
  have hdα : 0 ≤ |x - y| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have hxρ : x ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 * ρ ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (by norm_num) hρ.le]
    exact Real.rpow_le_rpow hx0.le hx2 (by norm_num)
  have hρh : 0 ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hρ.le _
  have hsq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hp0 : 0 ≤ (2 : ℝ) ^ (3 / 2 - α) := by positivity
  have hterm : ∀ j, ρ ^ (1 / 2 : ℝ) * |q (A j) - q (B j)| ≤
      (2 : ℝ) ^ (3 / 2 - α) * S * |x - y| ^ α := by
    intro j
    have h1 := far_chain (m := 0) (α := α) (f := q) hρ hb (hA j) (hB j)
    simp only [iteratedDerivWithin_zero] at h1
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hAB j) hα)
      (by positivity)
  have hsum0 : 0 ≤ ∑ j, |d j| * |q (A j) - q (B j)| :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc x ^ (1 / 2 : ℝ) * |∑ j, d j * (q (A j) - q (B j))|
      ≤ Real.sqrt 2 * ρ ^ (1 / 2 : ℝ) * ∑ j, |d j| * |q (A j) - q (B j)| := by
        apply mul_le_mul hxρ _ (abs_nonneg _) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl (fun j _ => abs_mul _ _)
    _ = Real.sqrt 2 * ∑ j, |d j| * (ρ ^ (1 / 2 : ℝ) * |q (A j) - q (B j)|) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ Real.sqrt 2 * ∑ j, |d j| * ((2 : ℝ) ^ (3 / 2 - α) * S * |x - y| ^ α) := by
        apply mul_le_mul_of_nonneg_left _ hsq0
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hterm j) (abs_nonneg _)
    _ = (2 : ℝ) ^ (2 - α) * (∑ j, |d j|) * S * |x - y| ^ α := by
        rw [← Finset.sum_mul, hpow]; ring

/-- Graph node C3-CT-MAIN#rho-extension, Lemma REFL: for `Σ_j d_j = 1`
and `q` with bounded weighted quotient set on `[0,ρ]`, the reflection `T_d q` has bounded
weighted quotient set on `[0,2ρ]` and `[T_d q]_(w,2ρ) ≤ 2^(2−α) (Σ_j |d_j|) [q]_(w,ρ)`
(order-`0` seminorms of the frozen carrier). -/
theorem reflExt_wSemi {α ρ : ℝ} {d : Fin 4 → ℝ} {q : ℝ → ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hρ : 0 < ρ) (hd : ∑ j, d j = 1) (hb : BddAbove (wSet 0 α ρ q)) :
    BddAbove (wSet 0 α (2 * ρ) (reflExt ρ d q)) ∧
      wSemi 0 α (2 * ρ) (reflExt ρ d q) ≤ (2 : ℝ) ^ (2 - α) * (∑ j, |d j|) * wSemi 0 α ρ q := by
  set S := wSemi 0 α ρ q with hS
  set D := ∑ j, |d j| with hD
  have hS0 : 0 ≤ S := wSemi_nonneg
  have hD1 : 1 ≤ D := by
    have h := Finset.abs_sum_le_sum_abs d Finset.univ
    rw [hd, abs_one] at h
    exact h
  have hp1 : 1 ≤ (2 : ℝ) ^ (2 - α) := Real.one_le_rpow (by norm_num) (by linarith)
  have hp0 : 0 ≤ (2 : ℝ) ^ (2 - α) := by positivity
  have hC : 0 ≤ (2 : ℝ) ^ (2 - α) * D * S := by positivity
  refine wSemi_le hC ?_
  intro x y hx0 hx2 hy0 hy2 hxy hxy2
  simp only [iteratedDerivWithin_zero]
  have hyx : x / 2 ≤ y := by
    rcases le_or_gt y x with h | h
    · rw [abs_of_nonneg (by linarith)] at hxy2; linarith
    · linarith
  have hxy3 : y ≤ 3 * x / 2 := by
    rcases le_or_gt y x with h | h
    · linarith
    · rw [abs_of_neg (by linarith)] at hxy2; linarith
  have hdα : 0 ≤ |x - y| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have hlam := ext3Lam_mem
  rcases le_or_gt x ρ with hxρ | hxρ <;> rcases le_or_gt y ρ with hyρ | hyρ
  · -- (1) both in `[0,ρ]`: the pair is admissible in `[0,ρ]`
    rw [reflExt_of_le hxρ, reflExt_of_le hyρ]
    have h1 := le_wSemi (m := 0) hb hx0 hxρ hy0 hyρ hxy hxy2
    simp only [iteratedDerivWithin_zero] at h1
    refine h1.trans ?_
    have hDS : S ≤ (2 : ℝ) ^ (2 - α) * D * S := by
      have : 1 ≤ (2 : ℝ) ^ (2 - α) * D := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_right hDS hdα
  · -- (4) `x ≤ ρ < y`: `T_d q(y) − T_d q(x) = Σ_j d_j [q(Y_j) − q(x)]`
    rw [reflExt_of_le hxρ]
    have hyρ' : ¬ y ≤ ρ := not_le.mpr hyρ
    simp only [reflExt, hyρ', ↓reduceIte]
    have he : (∑ j, d j * (q (ρ - ext3Lam j * (y - ρ)) - q x)) =
        ∑ j, d j * q (ρ - ext3Lam j * (y - ρ)) - q x := by
      rw [Finset.sum_congr rfl (fun j _ => mul_sub (d j) _ _), Finset.sum_sub_distrib,
        ← Finset.sum_mul, hd, one_mul]
    rw [← abs_neg, neg_sub, ← he]
    refine reflExt_sum_bound (A := fun j => ρ - ext3Lam j * (y - ρ)) (B := fun _ => x)
      hα hρ hb hx0 (by linarith) ?_ ?_ ?_
    · intro j
      obtain ⟨hl0, hl1⟩ := hlam j
      have hs0 : 0 ≤ y - ρ := by linarith
      have h1 : 0 ≤ ext3Lam j * (y - ρ) := mul_nonneg hl0.le hs0
      have h2 : ext3Lam j * (y - ρ) ≤ (y - ρ) / 2 := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · intro _
      exact ⟨by linarith, hxρ⟩
    · intro j
      obtain ⟨hl0, hl1⟩ := hlam j
      have hs0 : 0 ≤ y - ρ := by linarith
      have h1 : 0 ≤ ext3Lam j * (y - ρ) := mul_nonneg hl0.le hs0
      have h2 : ext3Lam j * (y - ρ) ≤ y - ρ := by nlinarith
      rw [abs_of_neg (by linarith : x - y < 0), abs_le]
      constructor <;> linarith
  · -- (3) `y ≤ ρ < x`: `T_d q(x) − T_d q(y) = Σ_j d_j [q(X_j) − q(y)]`
    rw [reflExt_of_le hyρ]
    have hxρ' : ¬ x ≤ ρ := not_le.mpr hxρ
    simp only [reflExt, hxρ', ↓reduceIte]
    have he : (∑ j, d j * (q (ρ - ext3Lam j * (x - ρ)) - q y)) =
        ∑ j, d j * q (ρ - ext3Lam j * (x - ρ)) - q y := by
      rw [Finset.sum_congr rfl (fun j _ => mul_sub (d j) _ _), Finset.sum_sub_distrib,
        ← Finset.sum_mul, hd, one_mul]
    rw [← he]
    refine reflExt_sum_bound (A := fun j => ρ - ext3Lam j * (x - ρ)) (B := fun _ => y)
      hα hρ hb hx0 hx2 ?_ ?_ ?_
    · intro j
      obtain ⟨hl0, hl1⟩ := hlam j
      have hs0 : 0 ≤ x - ρ := by linarith
      have h1 : 0 ≤ ext3Lam j * (x - ρ) := mul_nonneg hl0.le hs0
      have h2 : ext3Lam j * (x - ρ) ≤ (x - ρ) / 2 := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · intro _
      exact ⟨by linarith, hyρ⟩
    · intro j
      obtain ⟨hl0, hl1⟩ := hlam j
      have hs0 : 0 ≤ x - ρ := by linarith
      have h1 : 0 ≤ ext3Lam j * (x - ρ) := mul_nonneg hl0.le hs0
      have h2 : ext3Lam j * (x - ρ) ≤ x - ρ := by nlinarith
      rw [abs_of_pos (by linarith : 0 < x - y), abs_le]
      constructor <;> linarith
  · -- (2) both beyond `ρ`: `T_d q(x) − T_d q(y) = Σ_j d_j [q(X_j) − q(Y_j)]`
    have hxρ' : ¬ x ≤ ρ := not_le.mpr hxρ
    have hyρ' : ¬ y ≤ ρ := not_le.mpr hyρ
    simp only [reflExt, hxρ', hyρ', ↓reduceIte]
    have he : (∑ j, d j * (q (ρ - ext3Lam j * (x - ρ)) - q (ρ - ext3Lam j * (y - ρ)))) =
        ∑ j, d j * q (ρ - ext3Lam j * (x - ρ)) - ∑ j, d j * q (ρ - ext3Lam j * (y - ρ)) := by
      rw [Finset.sum_congr rfl (fun j _ => mul_sub (d j) _ _), Finset.sum_sub_distrib]
    rw [← he]
    refine reflExt_sum_bound (A := fun j => ρ - ext3Lam j * (x - ρ))
      (B := fun j => ρ - ext3Lam j * (y - ρ)) hα hρ hb hx0 hx2 ?_ ?_ ?_
    · intro j
      obtain ⟨hl0, hl1⟩ := hlam j
      have hs0 : 0 ≤ x - ρ := by linarith
      have h1 : 0 ≤ ext3Lam j * (x - ρ) := mul_nonneg hl0.le hs0
      have h2 : ext3Lam j * (x - ρ) ≤ (x - ρ) / 2 := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · intro j
      obtain ⟨hl0, hl1⟩ := hlam j
      have hs0 : 0 ≤ y - ρ := by linarith
      have h1 : 0 ≤ ext3Lam j * (y - ρ) := mul_nonneg hl0.le hs0
      have h2 : ext3Lam j * (y - ρ) ≤ (y - ρ) / 2 := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · intro j
      obtain ⟨hl0, hl1⟩ := hlam j
      have he2 : ρ - ext3Lam j * (x - ρ) - (ρ - ext3Lam j * (y - ρ)) = ext3Lam j * (y - x) := by
        ring
      rw [he2, abs_mul, abs_of_pos hl0, abs_sub_comm y x]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- Graph node C3-CT-MAIN#rho-extension, Lemma REFL, sup bound:
`sup_[0,2ρ] |T_d q| ≤ D sup_[0,ρ] |q|` for `Σ_j d_j = 1` (the reflected points lie in `[ρ/2, ρ]`). -/
theorem reflExt_abs_le {ρ B x : ℝ} {d : Fin 4 → ℝ} {q : ℝ → ℝ} (hρ : 0 < ρ) (hd : ∑ j, d j = 1)
    (hq : ∀ t ∈ Icc (0 : ℝ) ρ, |q t| ≤ B) (hx : x ∈ Icc (0 : ℝ) (2 * ρ)) :
    |reflExt ρ d q x| ≤ (∑ j, |d j|) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hq 0 ⟨le_rfl, hρ.le⟩)
  have hD1 : 1 ≤ ∑ j, |d j| := by
    have h := Finset.abs_sum_le_sum_abs d Finset.univ
    rw [hd, abs_one] at h
    exact h
  rcases le_or_gt x ρ with hxρ | hxρ
  · rw [reflExt_of_le hxρ]
    exact (hq x ⟨hx.1, hxρ⟩).trans (le_mul_of_one_le_left hB0 hD1)
  · have hxρ' : ¬ x ≤ ρ := not_le.mpr hxρ
    simp only [reflExt, hxρ', ↓reduceIte]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    obtain ⟨hl0, hl1⟩ := ext3Lam_mem j
    have hs0 : 0 ≤ x - ρ := by linarith
    have h1 : 0 ≤ ext3Lam j * (x - ρ) := mul_nonneg hl0.le hs0
    have h2 : ext3Lam j * (x - ρ) ≤ (x - ρ) / 2 := by nlinarith
    exact hq _ ⟨by linarith [hx.2], by linarith⟩

end CriticalCollapse.Rho254
