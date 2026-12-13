module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Graph node P52P-TOP: the radius
integrating factor propagates arbitrary outgoing data with general source
comparability, with a coefficient independent of the interval and fields. -/
theorem radius_transport_bound_general {u b A q C : ℝ} {r dr g dg f : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hA : 0 ≤ A) (hq : 1 ≤ q) (hC : 1 ≤ C)
    (hr : ∀ s ∈ Icc u b, HasDerivWithinAt r (dr s) (Icc u b) s)
    (hg : ∀ s ∈ Icc u b, HasDerivWithinAt g (dg s) (Icc u b) s)
    (hrlo : ∀ s ∈ Icc u b, |s|/C ≤ r s)
    (hrhi : ∀ s ∈ Icc u b, r s ≤ C*|s|)
    (hforce : ∀ s ∈ Icc u b, |f s| ≤ A*|s|^(q-1))
    (heq : ∀ s ∈ Icc u b, 2*dg s+(dr s/r s)*g s = f s) :
    |g u| ≤ C^2*(|g b|+A*|u|^q) := by
  have hCp : 0 < C := by linarith
  have hu : u < 0 := hub.trans_lt hb
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have hrpos : ∀ s ∈ Icc u b, 0 < r s := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hb
    exact (div_pos (abs_pos.mpr hs0.ne) hCp).trans_le (hrlo s hs)
  have hsu : ∀ s ∈ Icc u b, |s| ≤ |u| := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hb
    rw [abs_of_neg hs0,abs_of_neg hu]
    linarith [hs.1]
  let H := fun s => Real.sqrt (r s)*g s
  let M := C*Real.sqrt |u| *A*|u|^(q-1)/2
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
    have hsqrt : Real.sqrt (r s) ≤ C*Real.sqrt |u| := by
      have hh := (hrhi s hs).trans (mul_le_mul_of_nonneg_left (hsu s hs) hCp.le)
      have hc2 : C ≤ C^2 := by nlinarith
      have hr' : r s ≤ C^2*|u| := hh.trans (mul_le_mul_of_nonneg_right hc2 hx.le)
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · simpa only [mul_pow,Real.sq_sqrt hx.le] using hr' 
    have hpow := Real.rpow_le_rpow (abs_nonneg s) (hsu s hs) (by linarith : 0 ≤ q-1)
    have hf := (hforce s hs).trans (mul_le_mul_of_nonneg_left hpow hA)
    dsimp [M]
    rw [abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul hsqrt hf (abs_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)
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
  have hvar : |H b-H u| ≤ C*Real.sqrt |u| *A*|u|^q/2 := by
    have hh := hvariation.trans (mul_le_mul_of_nonneg_left hlen hM)
    dsimp [M] at hh
    calc
      _ ≤ C*Real.sqrt |u| *A*|u|^(q-1)/2*|u| := hh
      _ = _ := by rw [show C*Real.sqrt |u| *A*|u|^(q-1)/2*|u| =
        (C*Real.sqrt |u| *A/2)*(|u|^(q-1)*|u|) by ring,hpowe]; ring
  have hru : 0 < Real.sqrt (r u) := Real.sqrt_pos.mpr (hrpos u ⟨le_rfl,hub⟩)
  have hbu : Real.sqrt (r b) ≤ C*Real.sqrt |u| := by
    have hh := (hrhi b ⟨hub,le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left (hsu b ⟨hub,le_rfl⟩) hCp.le)
    have hc2 : C ≤ C^2 := by nlinarith
    have hr' : r b ≤ C^2*|u| := hh.trans (mul_le_mul_of_nonneg_right hc2 hx.le)
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · simpa only [mul_pow,Real.sq_sqrt hx.le] using hr' 
  have hsu2 : Real.sqrt |u| ≤ C*Real.sqrt (r u) := by
    have hh := (div_le_iff₀ hCp).mp (hrlo u ⟨le_rfl,hub⟩)
    have hc2 : C ≤ C^2 := by nlinarith
    have hr' : |u| ≤ C^2*r u := by
      nlinarith [mul_le_mul_of_nonneg_right hc2 (hrpos u ⟨le_rfl,hub⟩).le]
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · simpa only [mul_pow,Real.sq_sqrt (hrpos u ⟨le_rfl,hub⟩).le] using hr' 
  have ht := abs_add_le (H u-H b) (H b)
  rw [sub_add_cancel,abs_sub_comm] at ht
  dsimp [H] at ht hvar
  rw [abs_mul,abs_of_pos hru] at ht
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at ht
  have hm1 := mul_le_mul_of_nonneg_right hbu (abs_nonneg (g b))
  have hm2 := mul_le_mul_of_nonneg_right hsu2
    (show 0 ≤ C*(|g b|+A*|u|^q/2) by positivity)
  have hh : Real.sqrt (r u)*|g u| ≤
      Real.sqrt (r u)*(C^2*(|g b|+A*|u|^q)) := by
    nlinarith [mul_nonneg (show 0 ≤ C^2*Real.sqrt (r u) by positivity)
      (show 0 ≤ A*|u|^q by positivity)]
  exact le_of_mul_le_mul_left hh hru

/-- Graph node P52P-TOP: integrating
an outgoing trace and a weighted classical within-interval derivative preserves
the normal-jet weight with constants independent of the interval. -/
theorem outgoing_weighted_bound {u b A H q : ℝ} {g dg : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hA : 0 ≤ A) (hH : 0 ≤ H) (hq : 1 ≤ q)
    (hg : ∀ s ∈ Icc u b, HasDerivWithinAt g (dg s) (Icc u b) s)
    (hforce : ∀ s ∈ Icc u b, |dg s| ≤ A*|s|^(q-1))
    (hedge : |g b| ≤ H*|b|^q) :
    |g u| ≤ (H+A)*|u|^q := by
  have hu : u < 0 := hub.trans_lt hb
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have hsu : ∀ s ∈ Icc u b, |s| ≤ |u| := by
    intro s hs
    rw [abs_of_neg (hs.2.trans_lt hb),abs_of_neg hu]
    linarith [hs.1]
  have hd : ∀ s ∈ Icc u b, ‖dg s‖ ≤ A*|u|^(q-1) := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact (hforce s hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg s) (hsu s hs) (by linarith)) hA)
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hd
    (convex_Icc u b) (show u ∈ Icc u b from ⟨le_rfl,hub⟩)
    (show b ∈ Icc u b from ⟨hub,le_rfl⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hub)] at hv
  have hlen : b-u ≤ |u| := by rw [abs_of_neg hu]; linarith
  have hp : |u|^(q-1)*|u| = |u|^q := by
    rw [← Real.rpow_add_one hx.ne']; congr 1; ring
  have hv' : |g u-g b| ≤ A*|u|^q := by
    rw [abs_sub_comm]
    exact (hv.trans (mul_le_mul_of_nonneg_left hlen (by positivity))).trans_eq
      (by rw [mul_assoc,hp])
  have he := hedge.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg b) (hsu b ⟨hub,le_rfl⟩) (by linarith)) hH)
  have ht := abs_add_le (g u-g b) (g b)
  rw [sub_add_cancel] at ht
  linarith

end CriticalCollapse.ExtOwnerD
