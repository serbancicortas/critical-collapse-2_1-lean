module

public import CriticalCollapse.Proofs.RrChainB.ChartSeam
public import CriticalCollapse.Proofs.RrChainB.ChartSubinterval

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set RrChainB

private theorem normalizedSecond {H F f : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hF : ∀ y ∈ Icc a b, HasDerivWithinAt F (Real.exp (H y)) (Icc a b) y)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    let T := Icc (F a) (F b)
    iteratedDerivWithin 2 (f ∘ Function.invFunOn F (Icc a b)) T (F x) =
      Real.exp (-2*H x)*(iteratedDerivWithin 2 f (Icc a b) x-
        derivWithin H (Icc a b) x*derivWithin f (Icc a b) x) := by
  intro T
  let g := f ∘ Function.invFunOn F (Icc a b)
  have hd := rrF1ChDef_subintervalDiffeomorphism hab 1 hH hF
  have hg : ContDiffOn ℝ 2 g T := hf.comp hd.contDiffOn_inv hd.mapsTo_inv
  have hg₁ : ContDiffOn ℝ 1 (derivWithin g T) T :=
    hg.derivWithin hd.uniqueDiffOn' (by norm_num)
  have hVal : ∀ y ∈ Icc a b, g (F y) = f y :=
    fun y hy => congrArg f (hd.leftInvOn hy)
  have hFirst : ∀ y ∈ Icc a b, derivWithin g T (F y) = hatDerivative H (Icc a b) f y :=
    fun y hy => rrF1ChDef_subintervalPullbackFirst hab hy (hF y hy) hd.mapsTo
      (hg.differentiableOn (by norm_num) _ (hd.mapsTo hy)) hVal
  have hSecond := rrF1ChDef_subintervalPullbackFirst hab hx (hF x hx) hd.mapsTo
    (hg₁.differentiableOn (by norm_num) _ (hd.mapsTo hx)) hFirst
  rw [rrF1ChDef_second (uniqueDiffOn_Icc hab) hH hf hx] at hSecond
  simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hSecond

/-- RR-64-B2-SEAM (RR-64-B-C23 §5.5(ii)). Restrict a single classical
radius or scalar trace to the two closed sides and differentiate in the
actual normalized chart. The resulting third-jet jump depends only on
the second anomaly jet and the common first derivative. -/
theorem rr64b2Seam_normalizedThirdJump {a s b : ℝ} {H f : ℝ → ℝ}
    (has : a < s) (hsb : s < b) (hH : ContDiffOn ℝ 2 H (Icc s b))
    (hzero : derivWithin H (Icc s b) s = 0) (hf : ContDiffOn ℝ 3 f (Icc a b)) :
    let E := fun w => if s < w then H w else H s
    let F := renormalizedV E b
    let fLeft := f ∘ Function.invFunOn F (Icc a s)
    let fRight := f ∘ Function.invFunOn F (Icc s b)
    iteratedDerivWithin 3 fRight (Icc (F s) (F b)) (F s) -
      iteratedDerivWithin 3 fLeft (Icc (F a) (F s)) (F s) =
      -Real.exp (-3*H s)*iteratedDerivWithin 2 H (Icc s b) s *
        derivWithin f (Icc a b) s := by
  intro E F fLeft fRight
  have hLeft := Icc_subset_Icc (le_refl a) hsb.le
  have hRight := Icc_subset_Icc has.le (le_refl b)
  have hsl : s ∈ Icc a s := ⟨has.le,le_rfl⟩
  have hsr : s ∈ Icc s b := ⟨le_rfl,hsb.le⟩
  have hE : ContDiffOn ℝ 1 E (Icc a b) :=
    (rrF1ChDef_seamChart has hsb (hH.of_le (by norm_num)) hzero).1
  have hlEq : EqOn E (fun _ => H s) (Icc a s) :=
    fun w hw => ite_eq_right (not_lt_of_ge hw.2)
  have hrEq : EqOn E H (Icc s b) := by
    intro w hw
    rcases hw.1.lt_or_eq with h | rfl
    · exact ite_eq_left h
    · exact ite_eq_right (lt_irrefl _)
  have hFL (w : ℝ) (hw : w ∈ Icc a s) :
      HasDerivWithinAt F (Real.exp ((fun _ => H s) w)) (Icc a s) w := by
    rw [← hlEq hw]
    exact (rrF1ChDef_hasDerivWithinAt hE.continuousOn (hLeft hw)).mono hLeft
  have hFR (w : ℝ) (hw : w ∈ Icc s b) :
      HasDerivWithinAt F (Real.exp (H w)) (Icc s b) w := by
    rw [← hrEq hw]
    exact (rrF1ChDef_hasDerivWithinAt hE.continuousOn (hRight hw)).mono hRight
  have hFL3 := (rrF1ChDef_subintervalThird has contDiffOn_const hFL (hf.mono hLeft) hsl).2
  have hFR3 := (rrF1ChDef_subintervalThird hsb hH hFR (hf.mono hRight) hsr).2
  have hTransfer {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hsub : J ⊆ Icc a b)
      (hs : s ∈ J) (k : ℕ) (hk : k ≤ 3) :
      iteratedDerivWithin k f J s = iteratedDerivWithin k f (Icc a b) s := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hsub hJ (uniqueDiffOn_Icc (has.trans hsb))
      (hf.of_le (by exact_mod_cast hk)) hs]
  have hThirdL := hTransfer (uniqueDiffOn_Icc has) hLeft hsl 3 le_rfl
  have hThirdR := hTransfer (uniqueDiffOn_Icc hsb) hRight hsr 3 le_rfl
  have hFirstR := derivWithin_subset hRight (uniqueDiffOn_Icc hsb s hsr)
    (hf.differentiableOn (by norm_num) s (hRight hsr))
  change iteratedDerivWithin 3 (f ∘ Function.invFunOn F (Icc s b)) (Icc (F s) (F b)) (F s) -
    iteratedDerivWithin 3 (f ∘ Function.invFunOn F (Icc a s)) (Icc (F a) (F s)) (F s) = _
  rw [hFL3,hFR3,hThirdL,hThirdR,hFirstR,hzero]
  have hConst : derivWithin (fun _ : ℝ => H s) (Icc a s) s = 0 := by
    change derivWithin (Function.const ℝ (H s)) (Icc a s) s = 0
    simp only [derivWithin_const, Pi.zero_apply]
  simp only [hConst, iteratedDerivWithin_const, OfNat.ofNat_ne_zero, ite_false]
  ring

private theorem normalizedSecondLapseJumpAux {a s b : ℝ} {F H L : ℝ → ℝ}
    (has : a < s) (hsb : s < b) (hH : ContDiffOn ℝ 2 H (Icc s b))
    (hzero : derivWithin H (Icc s b) s = 0) (hL : ContDiffOn ℝ 2 L (Icc a b))
    (hFL : ∀ w ∈ Icc a s, HasDerivWithinAt F (Real.exp (H s)) (Icc a s) w)
    (hFR : ∀ w ∈ Icc s b, HasDerivWithinAt F (Real.exp (H w)) (Icc s b) w) :
    let LLeft := (L-(fun _ => H s)) ∘ Function.invFunOn F (Icc a s)
    let LRight := (L-H) ∘ Function.invFunOn F (Icc s b)
    iteratedDerivWithin 2 LRight (Icc (F s) (F b)) (F s) -
      iteratedDerivWithin 2 LLeft (Icc (F a) (F s)) (F s) =
      -Real.exp (-2*H s)*iteratedDerivWithin 2 H (Icc s b) s := by
  intro LLeft LRight
  have hLeft := Icc_subset_Icc (le_refl a) hsb.le
  have hRight := Icc_subset_Icc has.le (le_refl b)
  have hsl : s ∈ Icc a s := ⟨has.le,le_rfl⟩
  have hsr : s ∈ Icc s b := ⟨le_rfl,hsb.le⟩
  have hLL : ContDiffOn ℝ 2 L (Icc a s) := hL.mono hLeft
  have hLR : ContDiffOn ℝ 2 L (Icc s b) := hL.mono hRight
  have hConst : ContDiffOn ℝ 2 (fun _ : ℝ => H s) (Icc a s) := contDiffOn_const
  have hSecondL := normalizedSecond (F := F) (f := L-(fun _ : ℝ => H s))
    (H := fun _ : ℝ => H s) has hsl contDiffOn_const hFL (hLL.sub hConst)
  have hSecondR := normalizedSecond (F := F) (f := L-H) (H := H) hsb hsr (hH.of_le (by norm_num)) hFR (hLR.sub hH)
  have hTransfer {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hsub : J ⊆ Icc a b) (hs : s ∈ J) :
      iteratedDerivWithin 2 L J s = iteratedDerivWithin 2 L (Icc a b) s := by
    simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
    rw [iteratedFDerivWithin_subset hsub hJ (uniqueDiffOn_Icc (has.trans hsb)) hL hs]
  have hZeroL : derivWithin (fun _ : ℝ => H s) (Icc a s) s = 0 := by
    change derivWithin (Function.const ℝ (H s)) (Icc a s) s = 0
    simp only [derivWithin_const, Pi.zero_apply]
  have hLeftValue : iteratedDerivWithin 2 LLeft (Icc (F a) (F s)) (F s) =
      Real.exp (-2*H s)*iteratedDerivWithin 2 L (Icc a b) s := by
    calc
      _ = Real.exp (-2*H s) *
          (iteratedDerivWithin 2 (L-(fun _ => H s)) (Icc a s) s -
            derivWithin (fun _ => H s) (Icc a s) s *
              derivWithin (L-(fun _ => H s)) (Icc a s) s) := hSecondL
      _ = _ := by
        rw [hZeroL, zero_mul, sub_zero,
          iteratedDerivWithin_sub hsl (uniqueDiffOn_Icc has) (hLL s hsl) (hConst s hsl),
          hTransfer (uniqueDiffOn_Icc has) hLeft hsl]
        simp only [iteratedDerivWithin_const, OfNat.ofNat_ne_zero, ite_false, sub_zero]
  have hRightValue : iteratedDerivWithin 2 LRight (Icc (F s) (F b)) (F s) =
      Real.exp (-2*H s)*(iteratedDerivWithin 2 L (Icc a b) s -
        iteratedDerivWithin 2 H (Icc s b) s) := by
    calc
      _ = Real.exp (-2*H s) *
          (iteratedDerivWithin 2 (L-H) (Icc s b) s -
            derivWithin H (Icc s b) s * derivWithin (L-H) (Icc s b) s) := hSecondR
      _ = _ := by
        rw [hzero, zero_mul, sub_zero,
          iteratedDerivWithin_sub hsr (uniqueDiffOn_Icc hsb) (hLR s hsr) (hH s hsr),
          hTransfer (uniqueDiffOn_Icc hsb) hRight hsr]
  linear_combination hRightValue - hLeftValue

/-- RR-64-B2-SEAM (RR-64-B-C23 §5.5(ii)). The same normalized
chart gives the lapse jump after the logarithmic Jacobian is subtracted
on each side. The original logarithmic lapse has a single classical
second derivative across the seam. -/
theorem rr64b2Seam_normalizedSecondLapseJump {a s b : ℝ} {H L : ℝ → ℝ}
    (has : a < s) (hsb : s < b) (hH : ContDiffOn ℝ 2 H (Icc s b))
    (hzero : derivWithin H (Icc s b) s = 0) (hL : ContDiffOn ℝ 2 L (Icc a b)) :
    let E := fun w => if s < w then H w else H s
    let F := renormalizedV E b
    let LLeft := (L-(fun _ => H s)) ∘ Function.invFunOn F (Icc a s)
    let LRight := (L-H) ∘ Function.invFunOn F (Icc s b)
    iteratedDerivWithin 2 LRight (Icc (F s) (F b)) (F s) -
      iteratedDerivWithin 2 LLeft (Icc (F a) (F s)) (F s) =
      -Real.exp (-2*H s)*iteratedDerivWithin 2 H (Icc s b) s := by
  intro E F LLeft LRight
  have hLeft := Icc_subset_Icc (le_refl a) hsb.le
  have hRight := Icc_subset_Icc has.le (le_refl b)
  have hE : ContDiffOn ℝ 1 E (Icc a b) :=
    (rrF1ChDef_seamChart has hsb (hH.of_le (by norm_num)) hzero).1
  have hFL (w : ℝ) (hw : w ∈ Icc a s) :
      HasDerivWithinAt F (Real.exp (H s)) (Icc a s) w := by
    have hEq : E w = H s := ite_eq_right (not_lt_of_ge hw.2)
    rw [← hEq]
    exact (rrF1ChDef_hasDerivWithinAt hE.continuousOn (hLeft hw)).mono hLeft
  have hFR (w : ℝ) (hw : w ∈ Icc s b) :
      HasDerivWithinAt F (Real.exp (H w)) (Icc s b) w := by
    have hEq : E w = H w := by
      rcases hw.1.lt_or_eq with h | rfl
      · exact ite_eq_left h
      · exact ite_eq_right (lt_irrefl _)
    rw [← hEq]
    exact (rrF1ChDef_hasDerivWithinAt hE.continuousOn (hRight hw)).mono hRight
  exact normalizedSecondLapseJumpAux has hsb hH hzero hL hFL hFR

end CriticalCollapse.RrChainC
