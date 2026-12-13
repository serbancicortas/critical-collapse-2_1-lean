module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

/-- Graph node RII-BC (RII-MAIN-GAPS §6.4, order of constants): finitely
many parameter-only positive thresholds have one positive common cutoff. -/
lemma common_positive_cutoff (xs : List ℝ) (hxs : ∀ x ∈ xs, 0 < x) :
    ∃ U > 0, ∀ x ∈ xs, U ≤ x := by
  induction xs with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons x xs ih =>
    obtain ⟨V, hV, HV⟩ := ih (fun y hy => hxs y (by simp [hy]))
    refine ⟨min x V, lt_min (hxs x (by simp)) hV, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (HV y hy)

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1675):
two relative source errors combine at the same small power, with an explicit
point-independent coefficient. -/
lemma product_relative_error {a b A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (ha : |a| ≤ A * δ) (hb : |b| ≤ B * δ) :
    |(1 + a) * (1 + b) - 1| ≤ (A + B + A * B) * δ := by
  have hδ2 : δ * δ ≤ δ := by nlinarith
  calc
    _ = |a + b + a * b| := by congr 1; ring
    _ ≤ |a| + |b| + |a * b| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ A * δ + B * δ + (A * δ) * (B * δ) := by rw [abs_mul]; gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hδ2 (mul_nonneg hA hB)]

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1680–1685):
comparing two relative approximations to the same positive source model gives
the source multiplicative error for the integrating-factor expression. -/
lemma divide_relative_errors {h k d a b A B δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (ha : |a| ≤ A * δ) (hb : |b| ≤ B * δ)
    (hsmall : B * δ ≤ 1 / 2) (hh : h = d * (1 + a)) (hk : k = d * (1 + b)) :
    ∃ e : ℝ, |e| ≤ (2 * (A + B)) * δ ∧ h = k * (1 + e) := by
  have hb1 : 1 / 2 ≤ 1 + b := by linarith [(abs_le.mp hb).1]
  have hb0 : 0 < 1 + b := by linarith
  refine ⟨(a - b) / (1 + b), ?_, ?_⟩
  · rw [abs_div, abs_of_pos hb0]
    apply (div_le_iff₀ hb0).2
    have hab := (abs_sub a b).trans (add_le_add ha hb)
    have hab0 : 0 ≤ A + B := add_nonneg hA hB
    nlinarith [mul_le_mul_of_nonneg_left hb1 (mul_nonneg (by linarith : 0 ≤ 2 * (A + B)) hδ)]
  · rw [hh, hk]
    field_simp [hb0.ne']
    ring

end CriticalCollapse.RiiOwnerA
