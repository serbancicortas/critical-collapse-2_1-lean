module

public import CriticalCollapse.Proofs.O2Chain.SourceAverage

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-A3 (RR-O2 §6.2): on a long terminal interval,
a weight bounded below by `m s^p`, p>=0, has mass at least
`m (b/2)^(p+1)`. The coefficient is independent of both endpoints. -/
theorem o2A3_lowerMass {a b p m : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b / 2) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hw : ContinuousOn w (Icc a b))
    (hlo : ∀ s ∈ Icc a b, m * s ^ p ≤ w s) :
    m * (b / 2) ^ (p + 1) ≤ ∫ s in a..b, w s := by
  have hb : 0 < b := by linarith only [ha, hab]
  have hab' : a ≤ b := by linarith only [hab, hb]
  have hhalf : 0 < b / 2 := by positivity
  have hhalfle : b / 2 ≤ b := by linarith only [hb]
  have hsubA : Icc a (b / 2) ⊆ Icc a b := Icc_subset_Icc le_rfl hhalfle
  have hsubB : Icc (b / 2) b ⊆ Icc a b := Icc_subset_Icc hab le_rfl
  have hiA := (hw.mono hsubA).intervalIntegrable_of_Icc (μ := volume) hab
  have hiB := (hw.mono hsubB).intervalIntegrable_of_Icc (μ := volume) hhalfle
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hiA hiB
  have hI0 : 0 ≤ ∫ s in a..(b / 2), w s := by
    apply intervalIntegral.integral_nonneg hab
    intro s hs
    exact (mul_nonneg hm (Real.rpow_nonneg (ha.trans_le hs.1).le _)).trans (hlo s (hsubA hs))
  calc
    _ = (∫ s in (b / 2)..b, m * (b / 2) ^ p) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, Real.rpow_add hhalf, Real.rpow_one]
      ring
    _ ≤ ∫ s in (b / 2)..b, w s := by
      apply intervalIntegral.integral_mono_on hhalfle (intervalIntegrable_const) hiB
      intro s hs
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hhalf.le hs.1 hp) hm).trans
        (hlo s (hsubB hs))
    _ ≤ ∫ s in a..b, w s := by linarith only [hsplit, hI0]

/-- Graph node O2-A3 (RR-O2 §6.2; §5.1): the actual background
representation weight has a definite integral mass on the saturated long
interval. Its corrected boundary-lapse exponent cancels qe exactly. -/
theorem o2A3_sourceMass {a b q qe κ C B : ℝ} {γ J Q : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b / 2) (hq : 0 ≤ q) (hκ : 0 < κ) (hC : 0 < C)
    (hγ : ContinuousOn γ (Icc a b)) (hJ : ContinuousOn J (Icc a b))
    (hQ : ContinuousOn Q (Icc a b))
    (hγlo : ∀ s ∈ Icc a b, C⁻¹ * s ^ (-(q * (qe + 1))) ≤ γ s)
    (hγhi : ∀ s ∈ Icc a b, γ s ≤ C * s ^ (-(q * (qe + 1))))
    (hJQ : ∀ s ∈ Icc a b, |J s| + |Q s| ≤ B) :
    (κ * C⁻¹ * Real.exp (-B) / (2 : ℝ) ^ (q + 2)) * b ^ (q + 2) ≤
      ∫ s in a..b, κ * s * γ s * s ^ (q * (qe + 2)) * Real.exp (-J s + Q s) := by
  have hw : ContinuousOn
      (fun s => κ * s * γ s * s ^ (q * (qe + 2)) * Real.exp (-J s + Q s)) (Icc a b) :=
    (((continuousOn_id.const_mul κ).mul hγ).mul
      (continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne'))).mul
        (Real.continuous_exp.comp_continuousOn (hJ.neg.add hQ))
  have h := o2A3_lowerMass (p := 1 + q) ha hab (by linarith) (by positivity) hw
    (fun s hs => (o2M2_sourceWeight_comparable s q qe κ C B (γ s) (J s) (Q s)
      (ha.trans_le hs.1) hκ hC (hγlo s hs) (hγhi s hs) (hJQ s hs)).1)
  have hb : 0 < b := by linarith only [ha, hab]
  convert h using 1
  rw [show (1 + q) + 1 = q + 2 by ring, Real.div_rpow hb.le (by norm_num)]
  ring

/-- Graph node O2-A3 (RR-O2 §6.2): the integral lower bound gives
the precise suppression of the positive boundary summand. The non-saturated
case uses only positivity, so the statement includes a zero-length integral
at the matching curve. -/
theorem o2A3_integralSuppression {a b p m z X Y B0 : ℝ} {w : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ p) (hm : 0 < m)
    (hz : 0 < z) (hX : 0 < X) (hY : 0 < Y) (hB0 : 0 ≤ B0)
    (hw : ContinuousOn w (Icc a b))
    (hlo : ∀ s ∈ Icc a b, m * s ^ p ≤ w s)
    (hzY : z ≤ B0 * Y)
    (hsaturated : Y ≤ X → a ≤ b / 2)
    (hscale : (b / 2) ^ (p + 1) = X / (2 : ℝ) ^ (p + 1)) :
    z / (z + ∫ s in a..b, w s) ≤
      max 1 (B0 * (2 : ℝ) ^ (p + 1) / m) * min 1 (Y / X) := by
  have hW0 : 0 ≤ ∫ s in a..b, w s := by
    apply intervalIntegral.integral_nonneg hab
    intro s hs
    exact (mul_pos hm (Real.rpow_pos_of_pos (ha.trans_le hs.1) _)).le.trans (hlo s hs)
  have hden : 0 < z + ∫ s in a..b, w s := add_pos_of_pos_of_nonneg hz hW0
  by_cases hYX : Y ≤ X
  · rw [min_eq_right ((div_le_one hX).mpr hYX)]
    have hmass := o2A3_lowerMass ha (hsaturated hYX) hp hm.le hw hlo
    rw [hscale] at hmass
    have hpower : 0 < (2 : ℝ) ^ (p + 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hbound : z / (z + ∫ s in a..b, w s) ≤
        (B0 * (2 : ℝ) ^ (p + 1) / m) * (Y / X) := by
      calc
        _ ≤ (B0 * Y) / (m * (X / (2 : ℝ) ^ (p + 1))) := by
          gcongr
          linarith only [hmass, hz]
        _ = _ := by field_simp <;> ring
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos hY hX).le)
  · rw [min_eq_left ((le_div_iff₀ hX).mpr (by linarith only [not_le.mp hYX])), mul_one]
    exact ((div_le_one hden).mpr (by linarith only [hW0])).trans (le_max_left _ _)

end CriticalCollapse.O2Chain
