module

public import CriticalCollapse.Proofs.Upg277.H4RiiFixedCone

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Upg277

/-- Graph node H4-RII (H4-CHECK L196–201): the fourth scalar
jet is isolated from the third transport jet by the exact within-domain
Leibniz formula. Only pointwise C4 scalar regularity is used here. -/
theorem h4Rii_fourth_identity {a b x : ℝ} {s f : ℝ → ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (hs : ContDiffWithinAt ℝ 3 s (Icc a b) x)
    (hf : ContDiffWithinAt ℝ 4 f (Icc a b) x) :
    iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a b) v) (Icc a b) x =
      s x*iteratedDerivWithin 4 f (Icc a b) x+
      3*iteratedDerivWithin 1 s (Icc a b) x*iteratedDerivWithin 3 f (Icc a b) x+
      3*iteratedDerivWithin 2 s (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x+
      iteratedDerivWithin 3 s (Icc a b) x*derivWithin f (Icc a b) x := by
  have hd : ContDiffWithinAt ℝ 3 (derivWithin f (Icc a b)) (Icc a b) x :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num) hx
  have hh := iteratedDerivWithin_mul hx (uniqueDiffOn_Icc hab) hs hd
  change iteratedDerivWithin 3 (s*derivWithin f (Icc a b)) (Icc a b) x = _
  rw [hh]
  norm_num [Finset.sum_range_succ,← iteratedDerivWithin_succ',iteratedDerivWithin_one]

/-- Graph node H4-RII (H4-CHECK L196–204): all lower Leibniz
products and the inverse positive square root have finite bounds on a
fixed closed cone, chosen before V. The bounds follow from the C3 trace
and positive radius supplied by B0-REG41, without a uniform epsilon bound. -/
theorem h4Rii_lower_products_bounded {a b : ℝ} {s f : ℝ → ℝ}
    (hab : a < b) (hs : ContDiffOn ℝ 3 s (Icc a b)) (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < s x) :
    ∃ B Z : ℝ, 0 < B ∧ 0 < Z ∧
      (∀ x ∈ Icc a b, |(s x)⁻¹| ≤ Z) ∧
      (∀ x ∈ Icc a b,
        |3*iteratedDerivWithin 1 s (Icc a b) x*iteratedDerivWithin 3 f (Icc a b) x+
          3*iteratedDerivWithin 2 s (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x+
          iteratedDerivWithin 3 s (Icc a b) x*derivWithin f (Icc a b) x| ≤ B) := by
  have hc (g : ℝ → ℝ) (hg : ContDiffOn ℝ 3 g (Icc a b)) (j : ℕ) (hj : j ≤ 3) :
      ContinuousOn (iteratedDerivWithin j g (Icc a b)) (Icc a b) :=
    hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)
  have hlow : ContinuousOn
      (fun x => 3*iteratedDerivWithin 1 s (Icc a b) x*iteratedDerivWithin 3 f (Icc a b) x+
        3*iteratedDerivWithin 2 s (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x+
        iteratedDerivWithin 3 s (Icc a b) x*derivWithin f (Icc a b) x) (Icc a b) := by
    have hf1 : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) := by
      simpa only [iteratedDerivWithin_one] using hc f hf 1 (by omega)
    exact (((continuousOn_const.mul (hc s hs 1 (by omega))).mul (hc f hf 3 le_rfl)).add
      ((continuousOn_const.mul (hc s hs 2 (by omega))).mul (hc f hf 2 (by omega)))).add
      ((hc s hs 3 le_rfl).mul hf1)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hlow
  obtain ⟨Z,hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hs.continuousOn.inv₀ (fun x hx => (hpos x hx).ne'))
  refine ⟨max B 0+1,max Z 0+1,by positivity,by positivity,?_,?_⟩
  · intro x hx
    have hh := hZ x hx
    rw [Real.norm_eq_abs] at hh
    exact hh.trans
      ((le_max_left Z 0).trans (by linarith))
  · intro x hx
    have hh := hB x hx
    rw [Real.norm_eq_abs] at hh
    exact hh.trans
      ((le_max_left B 0).trans (by linarith))

/-- Graph node H4-RII (H4-CHECK L165–204): combine the exact
transport identity, R1F-INIT and the physical source-integral estimate,
then subtract the bounded lower products and divide by the positive
fixed-cone square root. The coefficient is fixed before V. Each named
input is a graph predecessor conclusion, not a fourth-jet estimate. -/
theorem h4Rii_fourth_of_transport {a u n D E K : ℝ} {s f initial curve : ℝ → ℝ}
    {q : ℝ → ℝ → ℝ}
    (ha : -1 ≤ a) (ha0 : a < 0) (hn : 4 ≤ n)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hB0REG41_s : ContDiffOn ℝ 3 s (Icc a 0))
    (hB0REG41_f : ContDiffOn ℝ 3 f (Icc a 0))
    (hB0IN41_pos : ∀ x ∈ Icc a 0, 0 < s x)
    (hB0IN41_smooth : ∀ x ∈ Ico a 0, ContDiffWithinAt ℝ 4 f (Icc a 0) x)
    (hcurve : ∀ x ∈ Ico a 0, u ≤ curve x)
    (hH4TRANS : ∀ x ∈ Ico a 0,
      iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x =
        initial x+∫ t in u..curve x, q t x)
    (hR1FINIT : ∀ x ∈ Ico a 0, |initial x| ≤ D*|x|^(n-4))
    (hH4Bookkeeping : ∀ x ∈ Ico a 0,
      (∫ t in u..curve x, |q t x|) ≤ E*(K+|x|^(h4RiiBeta n))) :
    ∃ C_u : ℝ, 0 < C_u ∧ ∀ x ∈ Ico a 0,
      |iteratedDerivWithin 4 f (Icc a 0) x| ≤
        C_u*(1+|x|^(min (0:ℝ) (h4RiiBeta n))) := by
  obtain ⟨B,Z,hB,hZ,hZbound,hBbound⟩ := h4Rii_lower_products_bounded ha0
    hB0REG41_s hB0REG41_f hB0IN41_pos
  let C_u := Z*(D+E*(K+1)+B+1)
  have hCU : 0 < C_u := by dsimp [C_u]; positivity
  refine ⟨C_u,hCU,?_⟩
  intro x hx
  have hx' : x ∈ Icc a 0 := ⟨hx.1,hx.2.le⟩
  have hxpos : 0 < |x| := abs_pos.mpr hx.2.ne
  have hx1 : |x| ≤ 1 := by rw [abs_of_neg hx.2]; linarith only [hx.1,ha]
  have hinit : |initial x| ≤ D := (hR1FINIT x hx).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hxpos.le hx1 (by linarith only [hn])) hD)
  have hpow : |x|^(h4RiiBeta n) ≤ |x|^(min (0:ℝ) (h4RiiBeta n)) :=
    Real.rpow_le_rpow_of_exponent_ge hxpos hx1 (min_le_right _ _)
  have hint := intervalIntegral.norm_integral_le_integral_norm
    (f := fun t => q t x) (μ := volume) (hcurve x hx)
  simp only [Real.norm_eq_abs] at hint
  have hY : |iteratedDerivWithin 3
      (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x| ≤
        D+E*(K+|x|^(min (0:ℝ) (h4RiiBeta n))) := by
    rw [hH4TRANS x hx]
    exact (abs_add_le _ _).trans (add_le_add hinit
      ((hint.trans (hH4Bookkeeping x hx)).trans (by gcongr)))
  let L := 3*iteratedDerivWithin 1 s (Icc a 0) x*iteratedDerivWithin 3 f (Icc a 0) x+
    3*iteratedDerivWithin 2 s (Icc a 0) x*iteratedDerivWithin 2 f (Icc a 0) x+
    iteratedDerivWithin 3 s (Icc a 0) x*derivWithin f (Icc a 0) x
  have hid := h4Rii_fourth_identity ha0 hx' (hB0REG41_s x hx') (hB0IN41_smooth x hx)
  have heq : iteratedDerivWithin 4 f (Icc a 0) x = (s x)⁻¹*
      (iteratedDerivWithin 3 (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x-L) := by
    rw [hid]
    dsimp [L]
    field_simp [(hB0IN41_pos x hx').ne']
    ring
  rw [heq,abs_mul]
  calc _ ≤ Z*(|iteratedDerivWithin 3
          (fun v => s v*derivWithin f (Icc a 0) v) (Icc a 0) x|+|L|) := by
         exact mul_le_mul (hZbound x hx') (abs_sub _ _) (abs_nonneg _) hZ.le
       _ ≤ Z*(D+E*(K+|x|^(min (0:ℝ) (h4RiiBeta n)))+B) := by
         gcongr
         exact hBbound x hx'
       _ ≤ C_u*(1+|x|^(min (0:ℝ) (h4RiiBeta n))) := by
         dsimp [C_u]
         rw [mul_assoc]
         apply mul_le_mul_of_nonneg_left _ hZ.le
         have hv : 0 ≤ |x|^(min (0:ℝ) (h4RiiBeta n)) := by positivity
         have hN : 0 ≤ D+E*K+B+1 := by positivity
         nlinarith only [mul_nonneg hN hv,hE]

end CriticalCollapse.H4Glue
