module

public import CriticalCollapse.Proofs.ZClass.Defs

/-!
# Elementary facts on `zDist` and on the `ℝ≥0∞`-valued seminorms

Bookkeeping lemmas: conversion between the `ℝ≥0∞` suprema of `Defs.lean` and real bounds.
-/

@[expose] public section

namespace CriticalCollapse
namespace ZClass

open scoped ENNReal

lemma zDist_nonneg (x y : ℝ × ℝ) : 0 ≤ zDist x y := Real.sqrt_nonneg _

lemma zDist_comm (x y : ℝ × ℝ) : zDist x y = zDist y x := by
  unfold zDist; congr 1; ring

lemma zDist_pos {x y : ℝ × ℝ} (h : x ≠ y) : 0 < zDist x y := by
  unfold zDist
  apply Real.sqrt_pos.2
  by_contra hle
  push Not at hle
  apply h
  have h1 : (x.1 - y.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
  have h2 : (x.2 - y.2) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
  have h1' : x.1 = y.1 := by nlinarith [pow_eq_zero_iff (n := 2) (a := x.1 - y.1) two_ne_zero]
  have h2' : x.2 = y.2 := by nlinarith [pow_eq_zero_iff (n := 2) (a := x.2 - y.2) two_ne_zero]
  exact Prod.ext h1' h2'

lemma ne_of_zDist_pos {x y : ℝ × ℝ} (h : 0 < zDist x y) : x ≠ y := by
  rintro rfl; simp [zDist] at h

lemma abs_fst_sub_le_zDist (x y : ℝ × ℝ) : |x.1 - y.1| ≤ zDist x y :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.2 - y.2)])

lemma abs_snd_sub_le_zDist (x y : ℝ × ℝ) : |x.2 - y.2| ≤ zDist x y :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (x.1 - y.1)])

lemma zDist_sq (x y : ℝ × ℝ) : zDist x y ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-! ### From real bounds to the `ℝ≥0∞` seminorms -/

lemma supNorm_le_ofReal {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ Ω, |f x| ≤ C) : supNorm Ω f ≤ ENNReal.ofReal C :=
  iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (h x hx)

lemma holderSemi_le_ofReal {β : ℝ} {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → |f x - f y| ≤ C * zDist x y ^ β) :
    holderSemi β Ω f ≤ ENNReal.ofReal C := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 < zDist x y ^ β := Real.rpow_pos_of_pos (zDist_pos hxy) β
  rw [div_le_iff₀ hd]
  exact h x hx y hy hxy

lemma weightedSemi_le_ofReal {α : ℝ} {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ Ω, ∀ y ∈ Ω, 0 < zDist x y → zDist x y ≤ x.1 / 2 →
      x.1 ^ (1 / 2 : ℝ) * |f x - f y| ≤ C * zDist x y ^ α) :
    weightedSemi α Ω f ≤ ENNReal.ofReal C := by
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 < zDist x y ^ α := Real.rpow_pos_of_pos hxy.1 α
  rw [div_le_iff₀ hd]
  exact h x hx y hy hxy.1 hxy.2

/-! ### From finite `ℝ≥0∞` seminorms to real bounds -/

lemma abs_le_supNorm {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hfin : supNorm Ω f ≠ ⊤)
    {x : ℝ × ℝ} (hx : x ∈ Ω) : |f x| ≤ (supNorm Ω f).toReal := by
  have : ENNReal.ofReal |f x| ≤ supNorm Ω f := by
    unfold supNorm; exact le_iSup₂ (f := fun x _ => ENNReal.ofReal |f x|) x hx
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 this

lemma abs_sub_le_holderSemi {β : ℝ} {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hfin : holderSemi β Ω f ≠ ⊤) {x y : ℝ × ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    |f x - f y| ≤ (holderSemi β Ω f).toReal * zDist x y ^ β := by
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (zDist_nonneg _ _) _)
  have hle : ENNReal.ofReal (|f x - f y| / zDist x y ^ β) ≤ holderSemi β Ω f := by
    unfold holderSemi
    refine le_trans ?_ (le_iSup₂ (f := fun x _ => ⨆ y ∈ Ω, ⨆ (_ : x ≠ y),
      ENNReal.ofReal (|f x - f y| / zDist x y ^ β)) x hx)
    refine le_trans ?_ (le_iSup₂ (f := fun y _ => ⨆ (_ : x ≠ y),
      ENNReal.ofReal (|f x - f y| / zDist x y ^ β)) y hy)
    exact le_iSup (f := fun (_ : x ≠ y) => ENNReal.ofReal (|f x - f y| / zDist x y ^ β)) hxy
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle
  have hd : 0 < zDist x y ^ β := Real.rpow_pos_of_pos (zDist_pos hxy) β
  rwa [div_le_iff₀ hd] at this

lemma weighted_le_weightedSemi {α : ℝ} {Ω : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hfin : weightedSemi α Ω f ≠ ⊤) {x y : ℝ × ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hpos : 0 < zDist x y) (hle : zDist x y ≤ x.1 / 2) :
    x.1 ^ (1 / 2 : ℝ) * |f x - f y| ≤ (weightedSemi α Ω f).toReal * zDist x y ^ α := by
  have hle' : ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |f x - f y| / zDist x y ^ α)
      ≤ weightedSemi α Ω f := by
    unfold weightedSemi
    refine le_trans ?_ (le_iSup₂ (f := fun x _ => ⨆ y ∈ Ω,
      ⨆ (_ : 0 < zDist x y ∧ zDist x y ≤ x.1 / 2),
      ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |f x - f y| / zDist x y ^ α)) x hx)
    refine le_trans ?_ (le_iSup₂ (f := fun y _ => ⨆ (_ : 0 < zDist x y ∧ zDist x y ≤ x.1 / 2),
      ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |f x - f y| / zDist x y ^ α)) y hy)
    exact le_iSup (f := fun (_ : 0 < zDist x y ∧ zDist x y ≤ x.1 / 2) =>
      ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |f x - f y| / zDist x y ^ α)) ⟨hpos, hle⟩
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle'
  have hd : 0 < zDist x y ^ α := Real.rpow_pos_of_pos hpos α
  rwa [div_le_iff₀ hd] at this

/-! ### One-variable versions -/

lemma abs_le_supNorm1 {J : Set ℝ} {G : ℝ → ℝ} (hfin : supNorm1 J G ≠ ⊤) {u : ℝ} (hu : u ∈ J) :
    |G u| ≤ (supNorm1 J G).toReal := by
  have : ENNReal.ofReal |G u| ≤ supNorm1 J G := by
    unfold supNorm1; exact le_iSup₂ (f := fun u _ => ENNReal.ofReal |G u|) u hu
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 this

lemma abs_sub_le_holderSemi1 {β : ℝ} {J : Set ℝ} {G : ℝ → ℝ} (hfin : holderSemi1 β J G ≠ ⊤)
    {u v : ℝ} (hu : u ∈ J) (hv : v ∈ J) :
    |G u - G v| ≤ (holderSemi1 β J G).toReal * |u - v| ^ β := by
  by_cases huv : u = v
  · subst huv; simp only [sub_self, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg le_rfl _)
  have hle : ENNReal.ofReal (|G u - G v| / |u - v| ^ β) ≤ holderSemi1 β J G := by
    unfold holderSemi1
    refine le_trans ?_ (le_iSup₂ (f := fun u _ => ⨆ v ∈ J, ⨆ (_ : u ≠ v),
      ENNReal.ofReal (|G u - G v| / |u - v| ^ β)) u hu)
    refine le_trans ?_ (le_iSup₂ (f := fun v _ => ⨆ (_ : u ≠ v),
      ENNReal.ofReal (|G u - G v| / |u - v| ^ β)) v hv)
    exact le_iSup (f := fun (_ : u ≠ v) => ENNReal.ofReal (|G u - G v| / |u - v| ^ β)) huv
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hle
  have hd : 0 < |u - v| ^ β := Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 huv)) β
  rwa [div_le_iff₀ hd] at this

/-! ### `ℝ≥0∞` arithmetic helpers -/

lemma ofReal_toReal_add_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb]

lemma ofReal_mul_toReal {c : ℝ} (hc : 0 ≤ c) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    ENNReal.ofReal (c * a.toReal) = ENNReal.ofReal c * a := by
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal ha]

end ZClass
end CriticalCollapse
