module

public import CriticalCollapse.Proofs.C3xK.Representations
public import CriticalCollapse.Proofs.C3xK.DRepresentations
public import CriticalCollapse.Proofs.DsS3.DS
public import CriticalCollapse.Proofs.ZClass.Z1Z2
public import CriticalCollapse.Proofs.ZClass.Z3
public import CriticalCollapse.Proofs.C3Ab3Full.FieldBridge

/-!
# C3X-H2 assembly, operator level

Source: §2.4 (L.289-324), step 4 "Assemble" (L.310): the
top-order seminorms of the third derivatives of `D[H_r]`, the second derivatives of `D[H_ω]`
and the second derivatives of `S[N]` in terms of `⟨·⟩` of the sources, using C3X-REP, C3X-DS,
C3X-Z3 and subadditivity of `⟨·⟩`.
-/

@[expose] public section
namespace CriticalCollapse.ReadyD179
open Set ZClass DsS3 Abel Loc4 Loc4b SideS SideS2 SideS3

/-- Subadditivity of the Hölder seminorm (sums). -/
theorem holderSemi_add_le {β : ℝ} {Ω : Set (ℝ × ℝ)} (f g : ℝ × ℝ → ℝ) :
    holderSemi β Ω (fun p => f p + g p) ≤ holderSemi β Ω f + holderSemi β Ω g := by
  unfold holderSemi
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hne => ?_
  have hd : 0 ≤ zDist x y ^ β := Real.rpow_nonneg (zDist_nonneg _ _) _
  calc ENNReal.ofReal (|f x + g x - (f y + g y)| / zDist x y ^ β)
      ≤ ENNReal.ofReal (|f x - f y| / zDist x y ^ β + |g x - g y| / zDist x y ^ β) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hd
        have : f x + g x - (f y + g y) = (f x - f y) + (g x - g y) := by ring
        rw [this]; exact abs_add_le _ _
    _ ≤ ENNReal.ofReal (|f x - f y| / zDist x y ^ β) +
          ENNReal.ofReal (|g x - g y| / zDist x y ^ β) := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add
        (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup (fun _ : x ≠ y => _) hne)))
        (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy (le_iSup (fun _ : x ≠ y => _) hne)))

/-- Subadditivity of the weighted seminorm (sums). -/
theorem weightedSemi_add_le {α : ℝ} {Ω : Set (ℝ × ℝ)} (f g : ℝ × ℝ → ℝ) :
    weightedSemi α Ω (fun p => f p + g p) ≤ weightedSemi α Ω f + weightedSemi α Ω g := by
  unfold weightedSemi
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy =>
    iSup_le fun hne => ?_
  have hd : 0 ≤ zDist x y ^ α := Real.rpow_nonneg (zDist_nonneg _ _) _
  have hx0 : 0 ≤ x.1 ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by
    have := hne.2; have := (zDist_nonneg x y); linarith) _
  calc ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |f x + g x - (f y + g y)| / zDist x y ^ α)
      ≤ ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |f x - f y| / zDist x y ^ α +
          x.1 ^ (1 / 2 : ℝ) * |g x - g y| / zDist x y ^ α) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hd
        have : f x + g x - (f y + g y) = (f x - f y) + (g x - g y) := by ring
        rw [this, ← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hx0
    _ ≤ ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |f x - f y| / zDist x y ^ α) +
          ENNReal.ofReal (x.1 ^ (1 / 2 : ℝ) * |g x - g y| / zDist x y ^ α) :=
        ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add
        (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy
          (le_iSup (fun _ : 0 < zDist x y ∧ zDist x y ≤ x.1 / 2 => _) hne)))
        (le_iSup₂_of_le x hx (le_iSup₂_of_le y hy
          (le_iSup (fun _ : 0 < zDist x y ∧ zDist x y ≤ x.1 / 2 => _) hne)))

/-- Subadditivity of `⟨·⟩` (sums). -/
theorem zSemi_add_le (α : ℝ) (Ω : Set (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ) :
    zSemi α Ω (fun p => f p + g p) ≤ zSemi α Ω f + zSemi α Ω g := by
  unfold zSemi
  calc _ ≤ (holderSemi (α - 1 / 2) Ω f + holderSemi (α - 1 / 2) Ω g) +
        (weightedSemi α Ω f + weightedSemi α Ω g) :=
        add_le_add (holderSemi_add_le f g) (weightedSemi_add_le f g)
    _ = _ := by ring

end CriticalCollapse.ReadyD179
