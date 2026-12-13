module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RadialEstimates

@[expose] public section
namespace CriticalCollapse.Cond

open Set

/-- Propagate the known second jet at the inner and exterior seams. This covers
the whole second strip and the first-strip points within ε of either end. -/
theorem COV_NEGFAM_first_strip_edges {a b s H J M C E ε : ℝ} {d f : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hbs : b < s) (hsH : s < H) (hsJ : s ≤ J)
    (he : 0 ≤ ε) (hM : 0 ≤ M) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hd : ContDiffOn ℝ 3 d (Icc 0 H)) (hf : ContDiffOn ℝ 3 f (Icc 0 J))
    (hWidth : s-b ≤ M*ε)
    (hSize : ∀ P ∈ [Icc a b, Icc b s], ∀ z ∈ P, |iteratedDerivWithin 3 d P z| ≤ M)
    (hLeft : |iteratedDerivWithin 2 d (Icc 0 a) a - iteratedDerivWithin 2 f (Icc 0 J) a| ≤ C*ε)
    (hRight : |iteratedDerivWithin 2 d (Icc s H) s - iteratedDerivWithin 2 f (Icc 0 J) s| ≤ E*ε) :
    let L := M + YClass.ckNorm 3 J f
    let B := C + E + L*(M+1)
    (∀ z ∈ Icc b s, |iteratedDerivWithin 2 d (Icc b s) z -
        iteratedDerivWithin 2 f (Icc 0 J) z| ≤ B*ε) ∧
    ∀ z ∈ Icc a b, z ≤ a+ε ∨ b-ε ≤ z →
      |iteratedDerivWithin 2 d (Icc a b) z - iteratedDerivWithin 2 f (Icc 0 J) z| ≤ B*ε := by
  intro L B
  let diff := fun P z => iteratedDerivWithin 2 d P z - iteratedDerivWithin 2 f (Icc 0 J) z
  have hs := (ha.trans hab).trans hbs
  have hL : 0 ≤ L := add_nonneg hM YClass.ckNorm_nonneg
  have transfer {x y z : ℝ} (hxy : x < y) (sub : Icc x y ⊆ Icc 0 H) (hz : z ∈ Icc x y) :
      diff (Icc x y) z = diff (Icc 0 H) z := by
    simp only [diff,iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset sub (uniqueDiffOn_Icc hxy) (uniqueDiffOn_Icc (hs.trans hsH))
      (hd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) hz]
  have step {x y z w : ℝ} (hxy : x < y) (sub : Icc x y ⊆ Icc 0 H)
      (bg : Icc x y ⊆ Icc 0 J) (hP : Icc x y ∈ [Icc a b,Icc b s])
      (hz : z ∈ Icc x y) (hw : w ∈ Icc x y) :
      |diff (Icc x y) z| ≤ |diff (Icc x y) w| + L*|z-w| := by
    have ud := uniqueDiffOn_Icc hxy
    have dd := (hd.mono sub).differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) ud
    have df := hf.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
      (uniqueDiffOn_Icc (hs.trans_le hsJ))
    have lip := (convex_Icc x y).norm_image_sub_le_of_norm_derivWithin_le
      (f := diff (Icc x y)) (dd.sub (df.mono bg)) (C := L) (by
        intro v hv
        simp only [diff,derivWithin_fun_sub (dd v hv) ((df.mono bg) v hv),
          derivWithin_subset bg (ud v hv) (df v (bg hv)),← iteratedDerivWithin_succ,Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (hSize _ hP v hv)
          (YClass.abs_le_ckNorm hf (le_refl 3) (bg hv)))) hw hz
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at lip
    linarith only [lip,abs_sub_abs_le_abs_sub (diff (Icc x y) z) (diff (Icc x y) w)]
  have sub₁ := Icc_subset_Icc ha.le (hbs.trans hsH).le
  have sub₂ := Icc_subset_Icc (ha.trans hab).le hsH.le
  have atS : |diff (Icc b s) s| ≤ E*ε := by
    change |diff (Icc s H) s| ≤ E*ε at hRight
    rwa [transfer hsH (Icc_subset_Icc_left hs.le) (left_mem_Icc.mpr hsH.le),
      ← transfer hbs sub₂ (right_mem_Icc.mpr hbs.le)] at hRight
  have right (z : ℝ) (hz : z ∈ Icc b s) : |diff (Icc b s) z| ≤ (E+L*M)*ε := by
    have h := step hbs sub₂ (Icc_subset_Icc (ha.trans hab).le hsJ) (by simp) hz (right_mem_Icc.mpr hbs.le)
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2)] at h
    have hw := mul_le_mul_of_nonneg_left (show -(z-s) ≤ M*ε by linarith only [hz.1,hWidth]) hL
    linarith only [h,hw,atS]
  have atB := right b (left_mem_Icc.mpr hbs.le)
  rw [transfer hbs sub₂ (left_mem_Icc.mpr hbs.le),
    ← transfer hab sub₁ (right_mem_Icc.mpr hab.le)] at atB
  change |diff (Icc 0 a) a| ≤ C*ε at hLeft
  rw [transfer ha (Icc_subset_Icc_right ((hab.trans hbs).trans hsH).le) (right_mem_Icc.mpr ha.le),
    ← transfer hab sub₁ (left_mem_Icc.mpr hab.le)] at hLeft
  constructor
  · intro z hz
    exact (right z hz).trans (mul_le_mul_of_nonneg_right (show E+L*M ≤ B by dsimp only [B]; linarith) he)
  · intro z hz hedge
    change |diff (Icc a b) z| ≤ B*ε
    have shift {w : ℝ} (hw : w ∈ Icc a b) := step hab sub₁ (Icc_subset_Icc ha.le (hbs.le.trans hsJ))
      (by simp) hz hw
    rcases hedge with left | right'
    · have h := shift (left_mem_Icc.mpr hab.le)
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)] at h
      have hw := mul_le_mul_of_nonneg_left (show z-a ≤ ε by linarith only [left]) hL
      have hb' : C+L ≤ B := by dsimp only [B]; nlinarith only [hE,mul_nonneg hL hM]
      exact (show _ ≤ (C+L)*ε by linarith only [h,hw,hLeft]).trans (mul_le_mul_of_nonneg_right hb' he)
    · have h := shift (right_mem_Icc.mpr hab.le)
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2)] at h
      have hw := mul_le_mul_of_nonneg_left (show -(z-b) ≤ ε by linarith only [right']) hL
      have hb' : E+L*M+L ≤ B := by dsimp only [B]; linarith
      exact (show _ ≤ (E+L*M+L)*ε by linarith only [h,hw,atB]).trans (mul_le_mul_of_nonneg_right hb' he)

end CriticalCollapse.Cond
