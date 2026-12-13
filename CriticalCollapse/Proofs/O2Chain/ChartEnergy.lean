module

public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange
public import CriticalCollapse.Proofs.O2Chain.Summability
public import CriticalCollapse.Proofs.O2Chain.Boundary

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-MJ (RR-O2 §4.3, T3): the background V-chart Jacobian
has total mass exactly |V(a)|-|V(b)| on a negative interval. -/
theorem o2Mj_chartJacobianMass (n : ℕ) (hn : 0 < n) {a b : ℝ}
    (hab : a ≤ b) (hb : b < 0) :
    (∫ t in Icc a b, (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)) =
      |a| ^ (1 / (2 * (n : ℝ))) - |b| ^ (1 / (2 * (n : ℝ))) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hβ : 0 < 1 / (2 * (n : ℝ)) := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, o2J2_powerIntegral hab hb hβ]
  field_simp

/-- Graph node O2-MJ (RR-O2 §0, §4.3, T3): the actual perturbed
matching curve has background V-size at most C|u|^(2-alpha), with one
constant fixed before epsilon. The small exponent mismatch is controlled
by the actual u_epsilon cutoff, without an additional power-comparison premise. -/
theorem o2Mj_curveChartMass
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ u : ℝ, u < 0 → u ≤ Elem.uEps ε →
      |vCurve ((1 - ε) * c) Λ u| ^ (1 / (2 * (n : ℝ))) ≤
        C * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) := by
  let T := 5 * (Real.log 4 + |Real.log (|Λ|)|)
  refine ⟨2 * Real.exp T, by positivity, ?_⟩
  intro ε hε u hu huε
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hnR]
  let β := 1 / (2 * (n : ℝ))
  let q := c ^ 2
  let qe := ((1 - ε) * c) ^ 2
  let δ := (q - qe) / (2 * (n : ℝ))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := by dsimp [β]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [hnR]
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 < q := by dsimp [q]; linarith [hq.1]
  have hqe0 : 0 < qe := by
    dsimp [qe]
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) hq0
  have hqqe : q - qe = ε * (2 - ε) * q := by dsimp [q, qe]; ring
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    rw [hqqe]
    exact div_nonneg (mul_nonneg (mul_nonneg hε.1.le (by linarith [hε.2])) hq0.le) (by positivity)
  have hδ : δ ≤ ε := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
    rw [hqqe]
    have hfactor : (2 - ε) * q ≤ 2 := by
      have hh := mul_le_mul_of_nonneg_left hq.2.1.le (by linarith [hε.2] : 0 ≤ 2 - ε)
      nlinarith only [hh, hε.1]
    have hh := mul_le_mul_of_nonneg_left hfactor hε.1.le
    nlinarith only [hh, mul_nonneg hε.1.le (by linarith only [hnR] : 0 ≤ 2 * (n : ℝ) - 2)]
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  have hue0 : 0 < |Elem.uEps ε| := abs_pos.mpr (Elem.uEps_neg hε.1).ne
  have hue : |Elem.uEps ε| ≤ |u| := by
    rw [abs_of_neg (Elem.uEps_neg hε.1), abs_of_neg hu]
    linarith only [huε]
  have hpower : |u| ^ (-δ) ≤ 2 := by
    calc
      _ ≤ |Elem.uEps ε| ^ (-δ) := Real.rpow_le_rpow_of_nonpos hue0 hue (by linarith only [hδ0])
      _ = (2 : ℝ) ^ (δ / ε) := by rw [Elem.bn01_abs_rpow]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_one hε.1).mpr hδ)
      _ = 2 := Real.rpow_one _
  have hexponent : β * (qe + 2) = (2 - c ^ 2 * (c ^ 2 + 1)) - δ := by
    dsimp [β, δ, q]
    rw [hc]
    field_simp
    <;> ring
  have hK := Riid288.curveK_pos ((1 - ε) * c) hΛ
  have hT : 0 ≤ T := by
    have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp [T]
    positivity
  have hKbound : Riid288.curveK ((1 - ε) * c) Λ ^ β ≤ Real.exp T := by
    rw [Real.rpow_def_of_pos hK]
    apply Real.exp_le_exp.mpr
    have hh := (le_abs_self _).trans (o2C2w_curveLogBound n hn c Λ ε hΛ hc hε.1.le hε.2)
    have hm := mul_le_mul_of_nonneg_left hh hβ.le
    have hm' := mul_le_mul_of_nonneg_right hβ1 hT
    nlinarith only [hm, hm']
  rw [Riid288.vCurve_eq hqe0, abs_neg, abs_of_pos (by positivity),
    Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul (abs_nonneg _),
    mul_comm (qe + 2) β, hexponent,
    show (2 - c ^ 2 * (c ^ 2 + 1)) - δ =
      (2 - c ^ 2 * (c ^ 2 + 1)) + (-δ) by ring,
    Real.rpow_add hu0]
  calc
    _ ≤ Real.exp T * (|u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) * 2) := by
      exact mul_le_mul hKbound
        (mul_le_mul_of_nonneg_left hpower (Real.rpow_nonneg (abs_nonneg _) _))
        (by positivity) (Real.exp_pos T).le
    _ = _ := by ring

/-- Graph node O2-MJ (RR-O2 §4.3, T3/T4): the actual D_u scalar
energy on the characteristic region, with the background V-Jacobian,
gets precisely the source gain 2-alpha from the B2 flux. Solution
regularity is used only on the true characteristic region. The complete
fixed-V B2 clause is written explicitly, with its source exponent delta2. -/
theorem o2Mj_secondBulkEnergy_power
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v M η : ℝ,
      a < 0 → a ≤ Elem.uEps ε → v < 0 → vCurve ((1 - ε) * c) Λ a ≤ v →
      0 ≤ M →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D Ω2 r φ → IsDoubleNullSolution 2 Λ D Ω2e re φe →
      characteristicRegion ((1 - ε) * c) Λ a v ⊆ D →
      let δu := fun p => partialU D φe p - (1 - ε) * partialU D φ p
      let δ2 := (5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
      (∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v,
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ t), |s| ^ (c ^ 2) * δu (s, t) ^ 2) ≤
          M * ε ^ 2 * |a| ^ (δ2 - 2 * η)) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
            (|s| ^ (c ^ 2) * δu (s, t) ^ 2)) ≤
        C * M * ε ^ 2 * |a| ^ (δ2 - 2 * η + (2 - c ^ 2 * (c ^ 2 + 1))) := by
  obtain ⟨C, hC, hcurve⟩ := o2Mj_curveChartMass n hn c Λ hΛ hc
  refine ⟨C, hC, ?_⟩
  intro ε hε a v M η ha haε hv hstart hM D Ω2 r φ Ω2e re φe hSol hSole hsub δu δ2 hB2
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 < c ^ 2 := by linarith [hq.1]
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) hq0
  have hn0 : 0 < n := by omega
  have hδu : ContinuousOn δu (characteristicRegion ((1 - ε) * c) Λ a v) :=
    (((contDiffOn_partialU (n := 1) hSole.2.2.2.2.1 hSole.2.1).continuousOn).sub
      (((contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn).const_mul (1 - ε))).mono hsub
  have hj : ContinuousOn (fun t : ℝ => (1 / (2 * (n : ℝ))) *
      |t| ^ (1 / (2 * (n : ℝ)) - 1)) (Icc (vCurve ((1 - ε) * c) Λ a) v) :=
    (continuousOn_id.abs.rpow_const
      (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).const_mul _
  have hbulk := o2Mj_secondBulkEnergy hqe hΛ ha hv hstart δu _ hδu hj
    (fun t ht => by positivity) hB2
  rw [o2Mj_chartJacobianMass n hn0 hstart hv] at hbulk
  have hE : 0 ≤ M * ε ^ 2 * |a| ^ (δ2 - 2 * η) := by positivity
  calc
    _ ≤ (M * ε ^ 2 * |a| ^ (δ2 - 2 * η)) *
        (|vCurve ((1 - ε) * c) Λ a| ^ (1 / (2 * (n : ℝ))) -
          |v| ^ (1 / (2 * (n : ℝ)))) := hbulk
    _ ≤ (M * ε ^ 2 * |a| ^ (δ2 - 2 * η)) *
        (C * |a| ^ (2 - c ^ 2 * (c ^ 2 + 1))) := by
      apply mul_le_mul_of_nonneg_left _ hE
      exact (sub_le_self _ (Real.rpow_nonneg (abs_nonneg _) _)).trans
        (hcurve ε hε a ha haε)
    _ = _ := by
      rw [Real.rpow_add (abs_pos.mpr ha.ne)]
      ring

end CriticalCollapse.O2Chain
