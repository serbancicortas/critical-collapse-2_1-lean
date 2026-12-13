module

public import CriticalCollapse.Proofs.O2Chain.CharacteristicMeasure
public import CriticalCollapse.Proofs.O2Chain.ChartEnergy

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3, T4): the actual mixed energy has
power 1+delta2/2-2eta and coefficient sqrt(M1 M2) epsilon², uniformly
in epsilon and both characteristic endpoints. The exact source B1 edge
plus bulk and B2 flux are used. The characteristic-domain Cauchy--Schwarz,
exchange, V-Jacobian mass and epsilon-dependent curve exponent are proved
in the imported helpers, rather than introduced as estimate assumptions. -/
theorem o2Mj_fourthEnergy_power
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v M1 M2 η : ℝ,
      a < 0 → a ≤ Elem.uEps ε → v < 0 → vCurve ((1 - ε) * c) Λ a ≤ v →
      0 ≤ M1 → 0 ≤ M2 →
      ∀ f g : ℝ × ℝ → ℝ,
      ContinuousOn f (characteristicRegion ((1 - ε) * c) Λ a v) →
      ContinuousOn g (characteristicRegion ((1 - ε) * c) Λ a v) →
      let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
      let δ2 := (5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
      ((∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t * f (a, t) ^ 2) +
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
          ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, j t * f (s, t) ^ 2 / |s|) ≤
          M1 * ε ^ 2 * |a| ^ (c ^ 2 * (c ^ 2 + 1) + c ^ 2 - 1 - 2 * η)) →
      (∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v,
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ t), |s| ^ (c ^ 2) * g (s, t) ^ 2) ≤
          M2 * ε ^ 2 * |a| ^ (δ2 - 2 * η)) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, j t * |f (s, t) * g (s, t)|) ≤
        C * Real.sqrt M1 * Real.sqrt M2 * ε ^ 2 * |a| ^ (1 + δ2 / 2 - 2 * η) := by
  obtain ⟨C0, hC0, hcurve⟩ := o2Mj_curveChartMass n hn c Λ hΛ hc
  refine ⟨Real.sqrt C0, Real.sqrt_pos.mpr hC0, ?_⟩
  intro ε hε a v M1 M2 η ha haε hv hstart hM1 hM2 f g hf hg j δ2 hB1 hB2
  let e1 := c ^ 2 * (c ^ 2 + 1) + c ^ 2 - 1 - 2 * η
  let e2 := δ2 - 2 * η
  let β := 2 - c ^ 2 * (c ^ 2 + 1)
  let e := 1 + δ2 / 2 - 2 * η
  let E1 := M1 * ε ^ 2 * |a| ^ e1
  let E2 := M2 * ε ^ 2 * |a| ^ e2
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 < c ^ 2 := by linarith [hq.1]
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) hq0
  have hn0 : 0 < n := by omega
  have hj : ContinuousOn j (Icc (vCurve ((1 - ε) * c) Λ a) v) :=
    (continuousOn_id.abs.rpow_const
      (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).const_mul _
  have hj0 : ∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v, 0 ≤ j t := fun t ht => by dsimp [j]; positivity
  have hmix := o2Mj_characteristicMixedEnergy hqe hΛ ha hv hstart hq.2.1.le f g j hf hg hj hj0 hB1 hB2
  have hmass : (∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t) ≤ C0 * |a| ^ β := by
    rw [o2Mj_chartJacobianMass n hn0 hstart hv]
    exact (sub_le_self _ (Real.rpow_nonneg (abs_nonneg _) _)).trans (hcurve ε hε a ha haε)
  have ha0 : 0 < |a| := abs_pos.mpr ha.ne
  have hE1 : 0 ≤ E1 := by dsimp [E1]; positivity
  have hE2 : 0 ≤ E2 := by dsimp [E2]; positivity
  have hpp : |a| ^ e1 * |a| ^ (1 - c ^ 2) * |a| ^ e2 * |a| ^ β = (|a| ^ e) ^ 2 := by
    rw [← Real.rpow_add ha0, ← Real.rpow_add ha0, ← Real.rpow_add ha0]
    have heq : e1 + (1 - c ^ 2) + e2 + β = e * 2 := by
      dsimp [e1, e2, β, e]
      ring
    rw [heq, Real.rpow_mul ha0.le, Real.rpow_two]
  have hprod : E1 * (|a| ^ (1 - c ^ 2) * E2 * (C0 * |a| ^ β)) =
      (Real.sqrt C0 * Real.sqrt M1 * Real.sqrt M2 * ε ^ 2 * |a| ^ e) ^ 2 := by
    dsimp [E1, E2]
    simp only [mul_pow, Real.sq_sqrt hC0.le, Real.sq_sqrt hM1, Real.sq_sqrt hM2]
    rw [← hpp]
    ring
  have htotal : E1 * (|a| ^ (1 - c ^ 2) * E2 * (∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t)) ≤
      E1 * (|a| ^ (1 - c ^ 2) * E2 * (C0 * |a| ^ β)) := by
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmass (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hE2)) hE1
  rw [← Real.sqrt_mul hE1] at hmix
  have hresult := hmix.trans (Real.sqrt_le_sqrt htotal)
  rw [hprod, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)] at hresult
  exact hresult

end CriticalCollapse.O2Chain
