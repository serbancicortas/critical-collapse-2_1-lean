module

public import CriticalCollapse.Proofs.Centre.Y2Split

/-! Graph node GT-CT-Y2#general-c: the derivative-ratio composition estimate for `𝒴`.
Source: L.83–87 L.355–360. -/

@[expose] public section

namespace CriticalCollapse
namespace Centre

open Set YClass

/-- Graph node GT-CT-Y2#general-c: composition by `h` preserves `𝒴` and has the
length-dependent split estimate for arbitrary derivative bounds `0 < a ≤ h′ ≤ b`. -/
theorem gtCtY2_generalC {α a b H ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (ha : 0 < a) (hab : a ≤ b) (hℓ : 0 < ℓ) {g h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 3 h (Icc 0 ℓ)) (h0 : h 0 = 0)
    (hh' : ∀ x ∈ Icc (0 : ℝ) ℓ,
      a ≤ derivWithin h (Icc 0 ℓ) x ∧ derivWithin h (Icc 0 ℓ) x ≤ b)
    (hbound : ckNorm 3 ℓ h ≤ H) (hg : MemY α (h ℓ) g) :
    MemY α ℓ (g ∘ h) ∧ yNorm α ℓ (g ∘ h) ≤
      max 1 (ℓ ^ (1 - (α - 1 / 2))) * (y2sCY a b H α + H) *
        yNorm α (h ℓ) g := by
  have hH : 0 ≤ H := ckNorm_nonneg.trans hbound
  have hH2 : supNorm ℓ (iteratedDerivWithin 2 h (Icc 0 ℓ)) ≤ H :=
    (supNorm_le_ckNorm hh (by norm_num)).trans hbound
  have hH3 : supNorm ℓ (iteratedDerivWithin 3 h (Icc 0 ℓ)) ≤ H :=
    (supNorm_le_ckNorm hh le_rfl).trans hbound
  rcases gtCtY2s_master hα ha hab hH hH hℓ hh h0 hh' hH2 hH3 hg with
    ⟨hmem, hC2, hS⟩
  refine ⟨hmem, ?_⟩
  set E := max 1 (ℓ ^ (1 - (α - 1 / 2)))
  set C := y2sCY a b H α
  have hE1 : 1 ≤ E := le_max_left _ _
  have hEp : ℓ ^ (1 - (α - 1 / 2)) ≤ E := le_max_right _ _
  have hE0 : 0 ≤ E := le_trans (by norm_num) hE1
  have hC0 : 0 ≤ C := by
    unfold C y2sCY
    have hb : 0 ≤ b := le_trans ha.le hab
    exact le_trans (by positivity) (le_max_left _ _)
  have hCg : max 1 b ^ 2 + (1 + 3 * b) * H ≤ C := by
    exact le_max_left _ _
  have hCcoef : max 1 b ^ 2 + H ≤ C := by
    have hb : 0 ≤ b := le_trans ha.le hab
    have hmul : 0 ≤ 3 * b * H := by positivity
    linarith [hCg]
  have hC3 : 3 * b * H ≤ C := by
    have hb : 0 ≤ b := le_trans ha.le hab
    have hmul : 0 ≤ 3 * b * H := by positivity
    have hmax : 0 ≤ max 1 b ^ 2 := by positivity
    nlinarith [hCg]
  have hCh : y2sCh a b α ≤ C := le_max_right _ _
  have hNorm0 : 0 ≤ ckNorm 2 (h ℓ) g := ckNorm_nonneg
  have hSemi0 : 0 ≤ ySemi α (h ℓ) g := ySemi_nonneg
  have hNorm1 : 0 ≤ ckNorm 1 (h ℓ) g := ckNorm_nonneg
  have hN1le : ckNorm 1 (h ℓ) g ≤ ckNorm 2 (h ℓ) g :=
    ckNorm_mono hg.1 (by norm_num)
  have hG2 : supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ))) ≤
      ckNorm 2 (h ℓ) g := supNorm_le_ckNorm hg.1 le_rfl
  have hG1 : supNorm (h ℓ) (iteratedDerivWithin 1 g (Icc 0 (h ℓ))) ≤
      ckNorm 1 (h ℓ) g :=
    supNorm_le_ckNorm (hg.1.of_le (by norm_num)) (by norm_num)
  have hEterm : 0 ≤ ℓ ^ (1 - (α - 1 / 2)) := Real.rpow_nonneg hℓ.le _
  have h3term : 0 ≤ 3 * b * H :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (le_trans ha.le hab)) hH
  have hSbound : ySemi α ℓ (g ∘ h) ≤
      E * C * ySemi α (h ℓ) g + E * (3 * b * H) * ckNorm 2 (h ℓ) g +
        E * H * ckNorm 1 (h ℓ) g := by
    calc ySemi α ℓ (g ∘ h) ≤ y2sCh a b α * ySemi α (h ℓ) g +
          3 * b * H * ℓ ^ (1 - (α - 1 / 2)) *
            supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ))) +
          ℓ ^ (1 - (α - 1 / 2)) * H *
            supNorm (h ℓ) (iteratedDerivWithin 1 g (Icc 0 (h ℓ))) := hS
      _ ≤ E * C * ySemi α (h ℓ) g + E * (3 * b * H) * ckNorm 2 (h ℓ) g +
            E * H * ckNorm 1 (h ℓ) g := by
          have hA : y2sCh a b α ≤ E * C := by
            calc y2sCh a b α ≤ C := hCh
              _ ≤ E * C := by nlinarith [mul_nonneg (sub_nonneg.mpr hE1) hC0]
          have hB : 3 * b * H * ℓ ^ (1 - (α - 1 / 2)) *
              supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ))) ≤
              E * (3 * b * H) * ckNorm 2 (h ℓ) g := by
            have hs2 := supNorm_nonneg (ℓ := h ℓ)
              (F := iteratedDerivWithin 2 g (Icc 0 (h ℓ)))
            calc _ = (3 * b * H) *
                  (ℓ ^ (1 - (α - 1 / 2)) *
                    supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ)))) := by ring
              _ ≤ (3 * b * H) *
                  (E * supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ)))) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hEp hs2) h3term
              _ = E * (3 * b * H) *
                    supNorm (h ℓ) (iteratedDerivWithin 2 g (Icc 0 (h ℓ))) := by ring
              _ ≤ _ := by
                    have hcoef : 0 ≤ E * (3 * b * H) := by positivity
                    nlinarith [mul_le_mul_of_nonneg_left hG2 hcoef]
          have hD : ℓ ^ (1 - (α - 1 / 2)) * H *
              supNorm (h ℓ) (iteratedDerivWithin 1 g (Icc 0 (h ℓ))) ≤
              E * H * ckNorm 1 (h ℓ) g := by
            have hs1 := supNorm_nonneg (ℓ := h ℓ)
              (F := iteratedDerivWithin 1 g (Icc 0 (h ℓ)))
            calc _ ≤ E * H * supNorm (h ℓ) (iteratedDerivWithin 1 g (Icc 0 (h ℓ))) := by
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hEp hH) hs1
              _ ≤ _ := by
                    have hcoef : 0 ≤ E * H := by positivity
                    exact mul_le_mul_of_nonneg_left hG1 hcoef
          nlinarith [mul_le_mul_of_nonneg_right hA hSemi0]
  have hnorm : yNorm α ℓ (g ∘ h) ≤
      E * C * yNorm α (h ℓ) g + E * H * ckNorm 1 (h ℓ) g := by
    unfold yNorm
    calc ckNorm 2 ℓ (g ∘ h) + ySemi α ℓ (g ∘ h)
        ≤ (max 1 b ^ 2 + H) * ckNorm 2 (h ℓ) g +
            (E * C * ySemi α (h ℓ) g + E * (3 * b * H) * ckNorm 2 (h ℓ) g +
              E * H * ckNorm 1 (h ℓ) g) := add_le_add hC2 hSbound
      _ ≤ E * C * (ckNorm 2 (h ℓ) g + ySemi α (h ℓ) g) +
            E * H * ckNorm 1 (h ℓ) g := by
          have hcoef : max 1 b ^ 2 + H + E * (3 * b * H) ≤ E * C := by
            have hA : 0 ≤ max 1 b ^ 2 + H := by positivity
            have hB : 0 ≤ 3 * b * H := h3term
            nlinarith [mul_nonneg (sub_nonneg.mpr hE1) hA,
              mul_le_mul_of_nonneg_left hCg hE0]
          have ht0 := mul_le_mul_of_nonneg_right hcoef hNorm0
          have ht1 : E * C * ySemi α (h ℓ) g ≤
              E * C * (ckNorm 2 (h ℓ) g + ySemi α (h ℓ) g) := by
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hNorm0)
              (mul_nonneg hE0 hC0)
          nlinarith [ht0, ht1]
  have hNle : ckNorm 1 (h ℓ) g ≤ yNorm α (h ℓ) g := by
    unfold yNorm
    exact le_trans hN1le (le_add_of_nonneg_right ySemi_nonneg)
  calc yNorm α ℓ (g ∘ h) ≤ E * C * yNorm α (h ℓ) g + E * H * yNorm α (h ℓ) g := by
        have hh := mul_le_mul_of_nonneg_left hNle (mul_nonneg hE0 hH)
        nlinarith [hnorm, hh]
    _ = E * (C + H) * yNorm α (h ℓ) g := by ring

/-- GT-CT-Y2#general-c in the main range `¼ ≤ h′ ≤ 1`, `ℓ ≤ 1`. -/
theorem gtCtY2_generalC_mainRange {α H ℓ : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {g h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 3 h (Icc 0 ℓ)) (h0 : h 0 = 0)
    (hh' : ∀ x ∈ Icc (0 : ℝ) ℓ,
      1 / 4 ≤ derivWithin h (Icc 0 ℓ) x ∧ derivWithin h (Icc 0 ℓ) x ≤ 1)
    (hbound : ckNorm 3 ℓ h ≤ H) (hg : MemY α (h ℓ) g) :
    MemY α ℓ (g ∘ h) ∧
      yNorm α ℓ (g ∘ h) ≤ (8 + 2 ^ 4 * (1 + H) ^ 3) * yNorm α (h ℓ) g := by
  have hh'correct : ∀ x ∈ Icc (0 : ℝ) ℓ,
      1 / 4 ≤ derivWithin h (Icc 0 ℓ) x ∧ derivWithin h (Icc 0 ℓ) x ≤ 1 := by
    intro x hx
    exact ⟨hh' x hx |>.1, by simpa using hh' x hx |>.2⟩
  have hH : 0 ≤ H := ckNorm_nonneg.trans hbound
  have hs := gtCtY2s_split hα (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) hH hH hℓ hℓ1 hh h0 hh'correct
    ((supNorm_le_ckNorm hh (by norm_num)).trans hbound)
    ((supNorm_le_ckNorm hh le_rfl).trans hbound) hg
  refine ⟨hs.1, ?_⟩
  have hCh : y2sCh (1 / 4) 1 α ≤ 9 := by
    have h := gtCtY2s_S1 (α := α) (by linarith [hα.1])
    unfold y2sCY at h
    exact (le_max_right _ _).trans h
  have hCbound : y2sCY (1 / 4) 1 H α ≤ 9 + 4 * H := by
    unfold y2sCY
    have hfirst : max 1 (1 : ℝ) ^ 2 + (1 + 3 * 1) * H = 1 + 4 * H := by norm_num
    rw [hfirst]
    exact max_le (by linarith) (by linarith)
  have hp : ℓ ^ (1 - (α - 1 / 2)) ≤ 1 :=
    Real.rpow_le_one hℓ.le hℓ1 (by linarith)
  have hnorm1 : ckNorm 1 (h ℓ) g ≤ yNorm α (h ℓ) g := by
    unfold yNorm
    exact le_trans (ckNorm_mono hg.1 (by norm_num))
      (le_add_of_nonneg_right ySemi_nonneg)
  have hg0 : 0 ≤ yNorm α (h ℓ) g := yNorm_nonneg
  have hbase : yNorm α ℓ (g ∘ h) ≤ (9 + 5 * H) * yNorm α (h ℓ) g := by
    have hN0 : 0 ≤ ckNorm 1 (h ℓ) g := ckNorm_nonneg
    have hpowH : ℓ ^ (1 - (α - 1 / 2)) * H ≤ H := by
      nlinarith [mul_le_mul_of_nonneg_right hp hH]
    calc yNorm α ℓ (g ∘ h) ≤ y2sCY (1 / 4) 1 H α * yNorm α (h ℓ) g +
          ℓ ^ (1 - (α - 1 / 2)) * H * ckNorm 1 (h ℓ) g := hs.2
      _ ≤ (9 + 4 * H) * yNorm α (h ℓ) g + H * yNorm α (h ℓ) g := by
            apply add_le_add (mul_le_mul_of_nonneg_right hCbound hg0)
            exact (mul_le_mul_of_nonneg_right hpowH hN0).trans
              (mul_le_mul_of_nonneg_left hnorm1 hH)
      _ = (9 + 5 * H) * yNorm α (h ℓ) g := by ring
  have hpoly : 9 + 5 * H ≤ 8 + 2 ^ 4 * (1 + H) ^ 3 := by nlinarith [sq_nonneg H]
  exact hbase.trans (mul_le_mul_of_nonneg_right hpoly hg0)

end Centre
end CriticalCollapse
