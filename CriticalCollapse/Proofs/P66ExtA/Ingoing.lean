module

public import CriticalCollapse.Proofs.P66ExtA.Taylor

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set

/-- Graph node P66-B (P66-CLOSE §5.2, B3-b): integrate the radius
difference from its zero outgoing endpoint value. The elementary supremum
bound suffices, without a loss of eta in the resulting asymptotic row. -/
theorem ingoingRadius_difference {a b D ε s : ℝ} {f g : ℝ → ℝ}
    (hb : b < 0) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hf : ∀ u ∈ Icc a b, HasDerivWithinAt f (g u) (Icc a b) u)
    (hfb : f b = 0)
    (hg : ∀ u ∈ Icc a b, |g u| ≤ D * ε * |u| ^ s) :
    ∀ u ∈ Icc a b, |f u| ≤ D * ε * |u| ^ (s+1) := by
  intro u hu
  have hu0 : u < 0 := hu.2.trans_lt hb
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc_left hu.1
  have hbnd : ∀ t ∈ Icc u b, |g t| ≤ D * ε * |u| ^ s := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hb
    have hat : |t| ≤ |u| := by rw [abs_of_neg ht0, abs_of_neg hu0]; linarith [ht.1]
    exact (hg t (hsub ht)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) hat hs) (by positivity))
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hf t (hsub ht)).mono hsub)
    (fun t ht => by simpa only [Real.norm_eq_abs] using hbnd t (Ico_subset_Icc_self ht))
    b (right_mem_Icc.mpr hu.2)
  have hle : b-u ≤ |u| := by rw [abs_of_neg hu0]; linarith
  have hM : 0 ≤ D*ε*|u|^s := by positivity
  have hh : |f u| ≤ D*ε*|u|^s*(b-u) := by
    simpa only [hfb, zero_sub, Real.norm_eq_abs, abs_neg] using h
  calc
    _ ≤ D*ε*|u|^s*|u| := hh.trans (mul_le_mul_of_nonneg_left hle hM)
    _ = _ := by rw [Real.rpow_add (abs_pos.mpr (ne_of_lt hu0)), Real.rpow_one]; ring

/-- Graph node P66-B (P66-CLOSE §5.2, B1): the Bondi n-phi difference
and background H2 imply the ingoing scalar row with the same uniform
constant CH+CD, under the reviewed eta<=2-alpha choice. -/
theorem ingoingScalar_bound {u ε α η CH CD A B : ℝ}
    (hu : u < 0) (hu1 : -1 ≤ u) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (_hCH : 0 ≤ CH) (hCD : 0 ≤ CD) (hη : η ≤ 2-α)
    (hBg : |A| ≤ CH*|u| ^ (-1 : ℝ))
    (hDiff : |B-(1-ε)*A| ≤ CD*ε*|u| ^ (1-α-η)) :
    |B| ≤ (CH+CD)*|u| ^ (-1 : ℝ) := by
  have hx : 0 < |u| := abs_pos.mpr (ne_of_lt hu)
  have hx1 : |u| ≤ 1 := by rw [abs_of_neg hu]; linarith
  have hp : |u| ^ (1-α-η) ≤ |u| ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have he : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hb : |(1-ε)*A| ≤ CH*|u| ^ (-1 : ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ 1*(CH*|u| ^ (-1 : ℝ)) := by gcongr
      _ = _ := one_mul _
  have hd : |B-(1-ε)*A| ≤ CD*|u| ^ (-1 : ℝ) := by
    calc
      _ ≤ CD*ε*|u| ^ (1-α-η) := hDiff
      _ ≤ CD*1*|u| ^ (-1 : ℝ) := by gcongr
      _ = _ := by ring
  have ht : |B| ≤ |B-(1-ε)*A|+|(1-ε)*A| := by
    have h := abs_add_le (B-(1-ε)*A) ((1-ε)*A)
    simpa only [sub_add_cancel] using h
  nlinarith

/-- Graph node P66-B (P66-CLOSE §5.2, B3-c): the two ingoing asymptotic
rows give the exact radius and negative-u-slope comparabilities after the
source smallness threshold. This is a purely numerical implication. -/
theorem ingoingComparability {u β C r ru : ℝ} (hu : u < 0)
    (_hC : 0 ≤ C) (hsmall : C*|u| ^ β ≤ 1/4)
    (hr : |r+u/2| ≤ C*|u| ^ (β+1)) (hru : |ru+1/2| ≤ C*|u| ^ β) :
    |u|/4 ≤ r ∧ r ≤ 3*|u|/4 ∧ 1/4 ≤ -ru ∧ -ru ≤ 3/4 := by
  have hx : 0 < |u| := abs_pos.mpr (ne_of_lt hu)
  rw [Real.rpow_add hx, Real.rpow_one] at hr
  have hm := mul_le_mul_of_nonneg_right hsmall hx.le
  obtain ⟨hrl,hrr⟩ := abs_le.mp hr
  obtain ⟨hul,hur⟩ := abs_le.mp hru
  rw [abs_of_neg hu] at hrl hrr hm ⊢
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> linarith

end CriticalCollapse.P66ExtA
