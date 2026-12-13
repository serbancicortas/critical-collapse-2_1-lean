module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.B0x287

open Set

/-- Graph node B0-HYP51#h1-threshold: integrating
an integrable u-derivative error gives a uniform logarithmic-profile error.
The initial error C0 and derivative coefficient A are fixed before the initial cone. -/
theorem h1_logError {c α A C0 a : ℝ} {φ φu : ℝ → ℝ}
    (hβ : 0 < 2 - α) (hA : 0 ≤ A) (ha : a < 0) (ha1 : |a| ≤ 1)
    (hφ : ContinuousOn φ (Ico a 0))
    (hder : ∀ s ∈ Ioo a 0, HasDerivAt φ (φu s) s)
    (herr : ∀ s ∈ Ioo a 0, |φu s - c / (|s|)| ≤ A * |s| ^ (1 - α))
    (hinit : |φ a + c * Real.log (-a)| ≤ C0) :
    ∀ u ∈ Ico a 0, |φ u + c * Real.log (-u)| ≤ C0 + A / (2 - α) := by
  intro u hu
  let β := 2 - α
  let g := fun s => φ s + c * Real.log (-s)
  let w := fun s => A / β * (-s) ^ β
  have hβ0 : 0 < β := hβ
  have hsub : Icc a u ⊆ Ico a 0 := fun s hs => ⟨hs.1, hs.2.trans_lt hu.2⟩
  have hgC : ContinuousOn g (Icc a u) :=
    (hφ.mono hsub).add
      ((continuousOn_id.neg.log (fun s hs => (neg_pos.mpr (hsub hs).2).ne')).const_mul c)
  have hwC : ContinuousOn w (Icc a u) :=
    (continuous_const.mul (continuous_id.neg.rpow_const (fun _ => Or.inr hβ0.le))).continuousOn
  have hgd : ∀ s ∈ Ioo a u, HasDerivAt g (φu s - c / |s|) s := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans hu.2
    have hd := (hder s ⟨hs.1, hs0⟩).add
      (((hasDerivAt_id s).neg.log (neg_pos.mpr hs0).ne').const_mul c)
    convert hd using 1 <;> simp [g, abs_of_neg hs0, div_eq_mul_inv]; rfl
  have hwd : ∀ s ∈ Ioo a u, HasDerivAt w (-A * (-s) ^ (1 - α)) s := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans hu.2
    have hd := (((hasDerivAt_id s).neg).rpow_const
      (p := β) (Or.inl (neg_pos.mpr hs0).ne')).const_mul (A / β)
    convert hd using 1
    dsimp only [Pi.neg_apply, id_eq]
    rw [show β - 1 = 1 - α by dsimp [β]; ring]
    field_simp [hβ0.ne']
    rfl
  have hanti : AntitoneOn (fun s => g s + w s) (Icc a u) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a u) (hgC.add hwC)
      (f' := fun s => φu s - c / |s| - A * (-s) ^ (1 - α))
    · intro s hs
      rw [interior_Icc] at hs
      convert ((hgd s hs).add (hwd s hs)).hasDerivWithinAt using 1; ring
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : s < 0 := hs.2.trans hu.2
      have hh := (abs_le.mp (herr s ⟨hs.1, hs0⟩)).2
      rw [abs_of_neg hs0] at hh ⊢
      linarith
  have hmono : MonotoneOn (fun s => g s - w s) (Icc a u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a u) (hgC.sub hwC)
      (f' := fun s => φu s - c / |s| + A * (-s) ^ (1 - α))
    · intro s hs
      rw [interior_Icc] at hs
      convert ((hgd s hs).sub (hwd s hs)).hasDerivWithinAt using 1; ring
    · intro s hs
      rw [interior_Icc] at hs
      have hs0 : s < 0 := hs.2.trans hu.2
      have hh := (abs_le.mp (herr s ⟨hs.1, hs0⟩)).1
      rw [abs_of_neg hs0] at hh ⊢
      linarith
  have hwa : w a ≤ A / β := by
    have hp : (-a) ^ β ≤ 1 :=
      Real.rpow_le_one (by linarith) (by simpa only [abs_of_neg ha] using ha1) hβ0.le
    exact (mul_le_mul_of_nonneg_left hp (div_nonneg hA hβ0.le)).trans_eq (mul_one _)
  have hwu : 0 ≤ w u := mul_nonneg (div_nonneg hA hβ0.le) (Real.rpow_nonneg (by linarith [hu.2]) _)
  have h1 := hanti ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
  have h2 := hmono ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
  have hga : |g a| ≤ C0 := hinit
  rw [abs_le] at hga ⊢
  dsimp only [g, β] at *
  constructor <;> linarith

/-- Graph node B0-HYP51#h1-threshold: the exact
exponential threshold converts a uniform O(1) logarithmic error into the source
two-sided comparison with coefficients c/2 and 3c/2. -/
theorem h1_threshold {c C a : ℝ} {φ : ℝ → ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (ha : a < 0) (hsmall : |a| ≤ Real.exp (-2 * C / c))
    (herr : ∀ u ∈ Ico a 0, |φ u + c * Real.log (-u)| ≤ C) :
    ∀ u ∈ Ico a 0,
      c / 2 * |Real.log (-u)| ≤ |φ u| ∧
      |φ u| ≤ 3 * c / 2 * |Real.log (-u)| := by
  intro u hu
  have hneg : -u > 0 := neg_pos.mpr hu.2
  have habs : -u ≤ |a| := by rw [abs_of_neg ha]; linarith [hu.1]
  have hexp : -u ≤ Real.exp (-2 * C / c) := habs.trans hsmall
  have hlog : Real.log (-u) ≤ -2 * C / c := (Real.log_le_iff_le_exp hneg).2 hexp
  have hlog0 : Real.log (-u) ≤ 0 := hlog.trans (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hc.le)
  have hbound : C ≤ c / 2 * |Real.log (-u)| := by
    rw [abs_of_nonpos hlog0]
    have hh := (le_div_iff₀ hc).mp hlog
    nlinarith
  have he := herr u hu
  have hupper : |φ u| ≤ C + c * |Real.log (-u)| := by
    calc
      |φ u| = |(φ u + c * Real.log (-u)) - c * Real.log (-u)| := by congr 1; ring
      _ ≤ |φ u + c * Real.log (-u)| + |c * Real.log (-u)| := abs_sub _ _
      _ ≤ C + c * |Real.log (-u)| := by rw [abs_mul, abs_of_pos hc]; linarith
  have hlower : c * |Real.log (-u)| ≤ C + |φ u| := by
    have hh := abs_sub (φ u + c * Real.log (-u)) (φ u)
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hc] at hh
    linarith
  constructor <;> nlinarith

end CriticalCollapse.B0x287
