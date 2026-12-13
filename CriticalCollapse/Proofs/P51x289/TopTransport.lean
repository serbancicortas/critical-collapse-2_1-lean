module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-dvk,
intermediate for L2281–2284 (P52-GAPS L219–225): the radius integrating
factor gives a uniform bound for the top transport equation. Only classical
within-interval derivatives and the source radius collar are assumed.
The source top exponent is greater than one, so a constant upper bound
for the weighted forcing suffices for the integration. -/
theorem radius_transport_bound {u b A q : ℝ} {r dr g dg f : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hA : 0 ≤ A) (hq : 1 ≤ q)
    (hr : ∀ s ∈ Icc u b, HasDerivWithinAt r (dr s) (Icc u b) s)
    (hg : ∀ s ∈ Icc u b, HasDerivWithinAt g (dg s) (Icc u b) s)
    (hrlo : ∀ s ∈ Icc u b, |s|/4 ≤ r s)
    (hrhi : ∀ s ∈ Icc u b, r s ≤ |s|)
    (hforce : ∀ s ∈ Icc u b, |f s| ≤ A*|s|^(q-1))
    (heq : ∀ s ∈ Icc u b, 2*dg s+(dr s/r s)*g s = f s) :
    |g u| ≤ 2*|g b|+A*|u|^q := by
  have hu : u < 0 := hub.trans_lt hb
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have hrpos : ∀ s ∈ Icc u b, 0 < r s := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hb
    exact (div_pos (abs_pos.mpr hs0.ne) (by norm_num)).trans_le (hrlo s hs)
  have hsu : ∀ s ∈ Icc u b, |s| ≤ |u| := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hb
    rw [abs_of_neg hs0,abs_of_neg hu]
    linarith [hs.1]
  let H := fun s => Real.sqrt (r s)*g s
  let M := Real.sqrt |u| *A*|u|^(q-1)/2
  have hd : ∀ s ∈ Icc u b,
      HasDerivWithinAt H (Real.sqrt (r s)*f s/2) (Icc u b) s := by
    intro s hs
    have hsr : 0 < Real.sqrt (r s) := Real.sqrt_pos.mpr (hrpos s hs)
    have hsqr := Real.sq_sqrt (hrpos s hs).le
    have hrec : dr s/(2*Real.sqrt (r s)) = Real.sqrt (r s)*(dr s/r s)/2 := by
      field_simp [(hrpos s hs).ne',hsr.ne']
      nlinarith only [congrArg (fun z : ℝ => z*dr s) hsqr]
    have hh := ((hr s hs).sqrt (hrpos s hs).ne').mul (hg s hs)
    convert hh using 1
    rw [hrec]
    calc
      Real.sqrt (r s)*f s/2 =
          Real.sqrt (r s)*(2*dg s+(dr s/r s)*g s)/2 := by rw [heq s hs]
      _ = _ := by ring
  have hderiv : ∀ s ∈ Icc u b, |Real.sqrt (r s)*f s/2| ≤ M := by
    intro s hs
    have hsqrt : Real.sqrt (r s) ≤ Real.sqrt |u| :=
      Real.sqrt_le_sqrt ((hrhi s hs).trans (hsu s hs))
    have hpow := Real.rpow_le_rpow (abs_nonneg s) (hsu s hs) (by linarith : 0 ≤ q-1)
    have hf := (hforce s hs).trans (mul_le_mul_of_nonneg_left hpow hA)
    dsimp [M]
    rw [abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul hsqrt hf (abs_nonneg _) (Real.sqrt_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)
    convert hh using 1
    ring
  have hvariation := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s hs => by simpa only [Real.norm_eq_abs] using hderiv s hs)
    (convex_Icc u b) (show u ∈ Icc u b from ⟨le_rfl,hub⟩) (show b ∈ Icc u b from ⟨hub,le_rfl⟩)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hub)] at hvariation
  have hlen : b-u ≤ |u| := by rw [abs_of_neg hu]; linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpowe : |u|^(q-1)*|u| = |u|^q := by
    rw [← Real.rpow_add_one hx.ne' (q-1)]
    congr 1
    ring
  have hvar : |H b-H u| ≤ Real.sqrt |u| *A*|u|^q/2 := by
    have hh := hvariation.trans (mul_le_mul_of_nonneg_left hlen hM)
    dsimp [M] at hh
    calc
      _ ≤ Real.sqrt |u| *A*|u|^(q-1)/2*|u| := hh
      _ = _ := by rw [show Real.sqrt |u| *A*|u|^(q-1)/2*|u| =
        (Real.sqrt |u| *A/2)*(|u|^(q-1)*|u|) by ring,hpowe]; ring
  have hru : 0 < Real.sqrt (r u) := Real.sqrt_pos.mpr (hrpos u ⟨le_rfl,hub⟩)
  have hbu : Real.sqrt (r b) ≤ Real.sqrt |u| :=
    Real.sqrt_le_sqrt ((hrhi b ⟨hub,le_rfl⟩).trans (hsu b ⟨hub,le_rfl⟩))
  have hsu2 : Real.sqrt |u| ≤ 2*Real.sqrt (r u) := by
    have hh := hrlo u ⟨le_rfl,hub⟩
    nlinarith [Real.sq_sqrt hx.le,Real.sq_sqrt (hrpos u ⟨le_rfl,hub⟩).le,
      Real.sqrt_nonneg |u|,Real.sqrt_nonneg (r u)]
  have ht := abs_add_le (H u-H b) (H b)
  rw [sub_add_cancel,abs_sub_comm] at ht
  dsimp [H] at ht hvar
  rw [abs_mul,abs_of_pos hru] at ht
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  have hm1 := mul_le_mul_of_nonneg_right hbu (abs_nonneg (g b))
  have hm2 := mul_le_mul_of_nonneg_right hsu2 (abs_nonneg (g b))
  have hm3 := mul_le_mul_of_nonneg_right hsu2 (show 0 ≤ A*|u|^q/2 by positivity)
  have hh : Real.sqrt (r u)*|g u| ≤ Real.sqrt (r u)*(2*|g b|+A*|u|^q) := by nlinarith
  exact le_of_mul_le_mul_left hh hru

end CriticalCollapse.P51x289
