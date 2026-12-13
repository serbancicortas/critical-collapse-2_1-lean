module

public import CriticalCollapse.Proofs.O2Chain.Concentration

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph nodes O2-M2 and O2-A3, source-weight calculation (RR-O2 §5.1,
L.232–245; corrected BG-CE exponent in C3): the background
weight has exact power `1+c²`. The dependence on `c_eps²` cancels between
the boundary lapse exponent and `k_bg`, before any estimate is taken. -/
theorem o2M2_sourceWeight_comparable (s q qe κ C B γ J Q : ℝ)
    (hs : 0 < s) (hκ : 0 < κ) (hC : 0 < C)
    (hγlo : C⁻¹ * s ^ (-(q * (qe + 1))) ≤ γ)
    (hγhi : γ ≤ C * s ^ (-(q * (qe + 1)))) (hJQ : |J| + |Q| ≤ B) :
    (κ * C⁻¹ * Real.exp (-B)) * s ^ (1 + q) ≤
        κ * s * γ * s ^ (q * (qe + 2)) * Real.exp (-J + Q) ∧
      κ * s * γ * s ^ (q * (qe + 2)) * Real.exp (-J + Q) ≤
        (κ * C * Real.exp B) * s ^ (1 + q) := by
  have hγpos : 0 < γ :=
    (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos hs _)).trans_le hγlo
  have hpow : s * s ^ (-(q * (qe + 1))) * s ^ (q * (qe + 2)) = s ^ (1 + q) := by
    calc
      _ = s ^ (1 : ℝ) * s ^ (-(q * (qe + 1))) * s ^ (q * (qe + 2)) := by
        rw [Real.rpow_one]
      _ = s ^ ((1 + -(q * (qe + 1))) + q * (qe + 2)) := by
        rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      _ = _ := by congr 1 <;> ring
  have helo : Real.exp (-B) ≤ Real.exp (-J + Q) := by
    apply Real.exp_le_exp.mpr
    linarith [le_abs_self J, neg_le_abs Q]
  have hehi : Real.exp (-J + Q) ≤ Real.exp B := by
    apply Real.exp_le_exp.mpr
    linarith [neg_le_abs J, le_abs_self Q]
  constructor
  · calc
      _ = κ * s * (C⁻¹ * s ^ (-(q * (qe + 1)))) * s ^ (q * (qe + 2)) *
          Real.exp (-B) := by rw [← hpow]; ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ κ * s * (C * s ^ (-(q * (qe + 1)))) * s ^ (q * (qe + 2)) *
          Real.exp B := by gcongr
      _ = _ := by rw [← hpow]; ring

/-- Graph nodes O2-M2 and O2-A3, source exponential-average estimate
(RR-O2 §5.1, L.232–253; §6.2): the precise background lapse power and the
bounded `J,Q` exponent give the uniform concentration bound for the actual
algebraic source weight `q_bg s^k_bg E_bg⁻¹`, with `κ=|Λ|/4`.
The estimate is uniform in `qe=c_eps²` and in both integration endpoints. -/
theorem o2M2_sourceLogAverage {a b q qe κ C B A ε S : ℝ}
    {γ J Q f : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hb1 : b ≤ 1) (hq : 0 ≤ q)
    (hκ : 0 < κ) (hC : 0 < C) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hS : 0 ≤ S)
    (hγ : ContinuousOn γ (Icc a b)) (hJ : ContinuousOn J (Icc a b))
    (hQ : ContinuousOn Q (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hγlo : ∀ s ∈ Icc a b, C⁻¹ * s ^ (-(q * (qe + 1))) ≤ γ s)
    (hγhi : ∀ s ∈ Icc a b, γ s ≤ C * s ^ (-(q * (qe + 1))))
    (hJQ : ∀ s ∈ Icc a b, |J s| + |Q s| ≤ B)
    (hfbound : ∀ s ∈ Icc a b, |f s| ≤ A * ε * (1 + Real.log (1 / s)))
    (hcutoff : A * ε * (1 + Real.log (1 / a)) ≤ S) :
    |Real.log
      ((∫ s in a..b,
          (κ * s * γ s * s ^ (q * (qe + 2)) * Real.exp (-J s + Q s)) * Real.exp (f s)) /
        (∫ s in a..b, κ * s * γ s * s ^ (q * (qe + 2)) * Real.exp (-J s + Q s)))| ≤
      Real.exp (2 * S) * A * ε *
        (1 + (κ * C * Real.exp B) / (κ * C⁻¹ * Real.exp (-B)) / ((1 + q) + 1)) *
          (1 + Real.log (1 / b)) := by
  have hw : ContinuousOn
      (fun s => κ * s * γ s * s ^ (q * (qe + 2)) * Real.exp (-J s + Q s))
      (Icc a b) :=
    (((continuousOn_id.const_mul κ).mul hγ).mul
      (continuousOn_id.rpow_const (fun s hs => Or.inl (ha.trans_le hs.1).ne'))).mul
        (Real.continuous_exp.comp_continuousOn (hJ.neg.add hQ))
  apply o2M2_concentratedLogAverage ha hab hb1 (by linarith : -1 < 1 + q)
    (by positivity) (by positivity) hA hε hS hw hf
    (fun s hs => (o2M2_sourceWeight_comparable s q qe κ C B (γ s) (J s) (Q s)
      (ha.trans_le hs.1) hκ hC (hγlo s hs) (hγhi s hs) (hJQ s hs)).1)
    (fun s hs => (o2M2_sourceWeight_comparable s q qe κ C B (γ s) (J s) (Q s)
      (ha.trans_le hs.1) hκ hC (hγlo s hs) (hγhi s hs) (hJQ s hs)).2)
    hfbound hcutoff

end CriticalCollapse.O2Chain
