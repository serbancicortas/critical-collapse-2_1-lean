module

public import CriticalCollapse.Proofs.O2Chain.BackgroundEnergy
public import CriticalCollapse.Proofs.O2Chain.CharacteristicHolder

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3, T2): the source B1 edge-plus-bulk
clause and the background du-phi bound give the exact power
(c²+1)/2-eta on the actual characteristic region. Complementary energy,
integrability and chart geometry are proved in the imported lemmas.
These are source-clause inputs, not a replacement full RR-64-C1 contract. -/
theorem o2Mj_secondEnergy_power
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v M B η : ℝ,
      a < 0 → a ≤ Elem.uEps ε → v < 0 →
      vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) → 0 ≤ M → 0 ≤ B →
      ∀ f h : ℝ × ℝ → ℝ,
      ContinuousOn f (characteristicRegion ((1 - ε) * c) Λ a v) →
      ContinuousOn h (characteristicRegion ((1 - ε) * c) Λ a v) →
      let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
      ((∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t * f (a, t) ^ 2) +
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
          ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
            j t * f (s, t) ^ 2 / |s|) ≤
          M * ε ^ 2 * |a| ^ (c ^ 2 * (c ^ 2 + 1) + c ^ 2 - 1 - 2 * η)) →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v, |h p| ≤ B / |p.1|) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, j t * |f (s, t) * h (s, t)|) ≤
        C * Real.sqrt M * B * ε * |a| ^ ((c ^ 2 + 1) / 2 - η) := by
  obtain ⟨C0, hC0, hbackground⟩ := o2Mj_firstBackgroundEnergy n hn c Λ hΛ hc
  refine ⟨Real.sqrt C0, Real.sqrt_pos.mpr hC0, ?_⟩
  intro ε hε a v M B η ha haε hv hstart hterminal hM hB f h hf hh j hB1 hpoint
  have hε0 : 0 ≤ ε := hε.1.le
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hj : ContinuousOn j (Icc (vCurve ((1 - ε) * c) Λ a) v) :=
    (continuousOn_id.abs.rpow_const
      (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).const_mul _
  have hj0 : ∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v, 0 ≤ j t := fun t ht => by dsimp [j]; positivity
  have holder := o2Mj_characteristicHolder (q := -1) hqe hΛ ha hv f h j hf hh hj hj0
  let e1 := c ^ 2 * (c ^ 2 + 1) + c ^ 2 - 1 - 2 * η
  let β := 2 - c ^ 2 * (c ^ 2 + 1)
  let E1 := M * ε ^ 2 * |a| ^ e1
  let D1 := C0 * B ^ 2 * |a| ^ β
  let e := (c ^ 2 + 1) / 2 - η
  have hedge : 0 ≤ ∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t * f (a, t) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun t ht => mul_nonneg (hj0 t ht) (sq_nonneg _))
  have henergy : (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
        j t * |s| ^ (-1 : ℝ) * f (s, t) ^ 2) ≤ E1 := by
    have hbulk : (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, j t * f (s, t) ^ 2 / |s|) ≤ E1 := by
      linarith only [hB1, hedge]
    simpa only [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hbulk
  have hdual := hbackground ε hε a v B ha haε hv hstart hterminal hB h hh hpoint
  have hE1 : 0 ≤ E1 := by dsimp [E1]; positivity
  have hresult := holder.trans (mul_le_mul (Real.sqrt_le_sqrt henergy)
    (Real.sqrt_le_sqrt (by simpa only [neg_neg, Real.rpow_one] using hdual))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hpp : |a| ^ e1 * |a| ^ β = (|a| ^ e) ^ 2 := by
    rw [← Real.rpow_add (abs_pos.mpr ha.ne)]
    have he : e1 + β = e * 2 := by dsimp [e1, β, e]; ring
    rw [he, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
  have hprod : E1 * D1 = (Real.sqrt C0 * Real.sqrt M * B * ε * |a| ^ e) ^ 2 := by
    dsimp [E1, D1]
    simp only [mul_pow, Real.sq_sqrt hC0.le, Real.sq_sqrt hM]
    rw [← hpp]
    ring
  change _ ≤ Real.sqrt E1 * Real.sqrt D1 at hresult
  rw [← Real.sqrt_mul hE1, hprod, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (by positivity)] at hresult
  exact hresult

/-- Graph node O2-MJ (RR-O2 §4.3, T3): the fixed-v source B2 flux
and both monomials in the background dV-phi bound give the exact power
1+delta2/2-eta. The characteristic exchange and the complementary
background integral are proved, not included as hypotheses. -/
theorem o2Mj_thirdEnergy_power
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v M B η : ℝ,
      -1 ≤ a → a < 0 → a ≤ Elem.uEps ε → v < 0 →
      vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) → 0 ≤ M → 0 ≤ B →
      ∀ g h : ℝ × ℝ → ℝ,
      ContinuousOn g (characteristicRegion ((1 - ε) * c) Λ a v) →
      ContinuousOn h (characteristicRegion ((1 - ε) * c) Λ a v) →
      let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
      let δ2 := (5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
      (∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v,
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ t), |s| ^ (c ^ 2) * g (s, t) ^ 2) ≤
          M * ε ^ 2 * |a| ^ (δ2 - 2 * η)) →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v,
        |h p| ≤ B * ((|p.2| ^ (1 / (2 * (n : ℝ)))) ^ ((n : ℝ) - 1) *
          |p.1| ^ (-(1 / 2 : ℝ)) + |p.1| ^ (c ^ 2 + 1))) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, j t * |g (s, t) * h (s, t)|) ≤
        C * Real.sqrt M * B * ε * |a| ^ (1 + δ2 / 2 - η) := by
  obtain ⟨Cb, hCb, hbackground⟩ := o2Mj_secondBackgroundEnergy n hn c Λ hΛ hc
  obtain ⟨Cv, hCv, hcurve⟩ := o2Mj_curveChartMass n hn c Λ hΛ hc
  refine ⟨Real.sqrt (Cv * Cb), Real.sqrt_pos.mpr (mul_pos hCv hCb), ?_⟩
  intro ε hε a v M B η ha1 ha haε hv hstart hterminal hM hB g h hg hh j δ2 hB2 hpoint
  have hε0 : 0 ≤ ε := hε.1.le
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hn0 : 0 < n := by omega
  have hj : ContinuousOn j (Icc (vCurve ((1 - ε) * c) Λ a) v) :=
    (continuousOn_id.abs.rpow_const
      (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).const_mul _
  have hj0 : ∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v, 0 ≤ j t := fun t ht => by dsimp [j]; positivity
  have holder := o2Mj_characteristicHolder (q := c ^ 2) hqe hΛ ha hv g h j hg hh hj hj0
  let α := c ^ 2 * (c ^ 2 + 1)
  let β := 2 - α
  let e1 := δ2 - 2 * η + β
  let E1 := Cv * M * ε ^ 2 * |a| ^ e1
  let D1 := Cb * B ^ 2 * |a| ^ α
  let e := 1 + δ2 / 2 - η
  have hbulk := o2Mj_secondBulkEnergy hqe hΛ ha hv hstart g j hg hj hj0 hB2
  have henergy : (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
        j t * |s| ^ (c ^ 2) * g (s, t) ^ 2) ≤ E1 := by
    have hmass : (∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t) ≤ Cv * |a| ^ β := by
      rw [o2Mj_chartJacobianMass n hn0 hstart hv]
      exact (sub_le_self _ (Real.rpow_nonneg (abs_nonneg _) _)).trans
        (hcurve ε hε a ha haε)
    calc
      _ ≤ (M * ε ^ 2 * |a| ^ (δ2 - 2 * η)) *
          ∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t := by
        convert hbulk using 1 <;> simp only [mul_assoc]
      _ ≤ (M * ε ^ 2 * |a| ^ (δ2 - 2 * η)) * (Cv * |a| ^ β) := by
        exact mul_le_mul_of_nonneg_left hmass
          (mul_nonneg (mul_nonneg hM (sq_nonneg ε)) (Real.rpow_nonneg (abs_nonneg a) _))
      _ = E1 := by
        dsimp [E1, e1]
        rw [Real.rpow_add (abs_pos.mpr ha.ne)]
        ring
  have hdual := hbackground ε hε a v B ha1 ha haε hv hstart hterminal hB h hh hpoint
  have hresult := holder.trans (mul_le_mul (Real.sqrt_le_sqrt henergy)
    (Real.sqrt_le_sqrt hdual) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hpp : |a| ^ e1 * |a| ^ α = (|a| ^ e) ^ 2 := by
    rw [← Real.rpow_add (abs_pos.mpr ha.ne)]
    have he : e1 + α = e * 2 := by dsimp [e1, β, e]; ring
    rw [he, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
  have hprod : E1 * D1 =
      (Real.sqrt (Cv * Cb) * Real.sqrt M * B * ε * |a| ^ e) ^ 2 := by
    dsimp [E1, D1]
    simp only [mul_pow, Real.sq_sqrt (mul_pos hCv hCb).le, Real.sq_sqrt hM]
    rw [← hpp]
    ring
  change _ ≤ Real.sqrt E1 * Real.sqrt D1 at hresult
  rw [← Real.sqrt_mul (by dsimp [E1]; positivity), hprod,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)] at hresult
  exact hresult

end CriticalCollapse.O2Chain
