module

public import CriticalCollapse.Proofs.Rii295.BootstrapInitial
public import CriticalCollapse.Proofs.Rii283.RadiusBounds
public import CriticalCollapse.Proofs.Riixi300.RiiXi
public import CriticalCollapse.Proofs.NonColl.RealChart

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory Rii295 Rii283 RiiX2 Riixi300

/-- Graph node L94-AUDIT (L1294-CLOSE §3.1, arXiv v1 L.1592–1602):
for every real parameter in the source range, the two geometric errors
on the matching curve have the improved initial bounds and both energy
integrals start on degenerate intervals. The standing constant A fixes
the smallness threshold before the cone and all the solution fields. -/
theorem l94Audit_realBootstrapInitial {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        HasCurveCData c Λ uIn D A Ω2 r φ →
        (∀ p ∈ curveC c Λ uIn, 0 < Ω2 p) →
        ∀ p ∈ curveC c Λ uIn,
          let α := alphaC c
          let γ := Ω2 p / partialV D r p
          let VC : ℝ → ℝ := fun u => l94VChart m (vCurve c Λ u)
          let uCV : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
          |γ - gammaA c Λ p| ≤ C * |p.1| ^ (c ^ 2 + 2 - α) * |vCurve c Λ p.1| ^ (-c ^ 2) ∧
          |partialV D r p - dvRA c Λ p| ≤ C * |p.1| ^ (2 - α) ∧
          (∀ δ₁ δ₂ : ℝ, 2 - α < δ₁ → 0 < δ₂ →
            ∀ ψ : ℝ × ℝ → ℝ,
              let E := (fun q : ℝ × ℝ => (q.1, l94VChart m q.2)) ''
                regionIIUVRect c Λ uIn p.1 p.2
              let eU := partialU E ψ
              let eV := partialV E ψ
              ((∫ W in VC p.1..VC p.1, eV (p.1, W) ^ 2) +
                (∫ u' in p.1..uCV (VC p.1), ∫ W in VC u'..VC p.1, |u'|⁻¹ * eV (u', W) ^ 2) ≤
                (1 / 2) * |p.1| ^ δ₁) ∧
              ((∫ u' in p.1..uCV (VC p.1), |u'| ^ (c ^ 2) * eU (u', VC p.1) ^ 2) ≤
                (1 / 2) * |p.1| ^ δ₂)) ∧
          |γ - gammaA c Λ p| ≤ (1 / 2) * |p.1| ^ ((2 - α) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
          |partialV D r p - dvRA c Λ p| ≤ (1 / 2) * |p.1| ^ ((2 - α) / 2) *
            (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  intro m
  have hm : 0 < m := by
    dsimp [m]
    exact one_div_pos.mpr (by linarith)
  let q := c ^ 2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := hc1
  let α₀ := q * (q + 1)
  have hα₀ : 0 < 2 - α₀ := by
    dsimp [α₀]
    nlinarith [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by positivity)]
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  let C₁ : ℝ := 2 * A * (4 : ℝ) ^ (1 / 2 - 2 * q)
  let C₂ : ℝ := A + 1 / (2 * (q + 2))
  let C : ℝ := max C₁ C₂
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity
  have hC : 0 < C := lt_max_of_lt_left hC₁
  let b₁ : ℝ := (1 / (4 * A)) ^ (1 / (2 - α₀))
  let b₃ : ℝ := ((4 : ℝ) ^ (-2 * q - 1 / 2) * |Λ|) ^ (1 / (2 - α₀))
  let b₄ : ℝ := (1 / (4 * C₁)) ^ (2 / (2 - α₀))
  let b₅ : ℝ := (1 / (2 * C₂)) ^ (2 / (2 - α₀))
  have hb₁ : 0 < b₁ := Real.rpow_pos_of_pos (by positivity) _
  have hb₃ : 0 < b₃ := Real.rpow_pos_of_pos (by positivity) _
  have hb₄ : 0 < b₄ := Real.rpow_pos_of_pos (by positivity) _
  have hb₅ : 0 < b₅ := Real.rpow_pos_of_pos (by positivity) _
  let M : ℝ := min b₁ (min b₃ (min b₄ b₅))
  have hM : 0 < M := lt_min hb₁ (lt_min hb₃ (lt_min hb₄ hb₅))
  refine ⟨M, hM, C, hC, ?_⟩
  intro uIn huIn D Ω2 r φ hdata hΩpos p hp
  have hc2 : 0 < c ^ 2 := hq
  have hcne : c ≠ 0 := by intro h; simp [h] at hc2
  have hαeq : alphaC c = α₀ := rfl
  have h2α : 0 < 2 - alphaC c := by rw [hαeq]; exact hα₀
  have hpC := Riid288.mem_curveC_iff_vCurve.mp hp
  have hu0 : p.1 < 0 := hpC.1.2
  have hp2 : p.2 = vCurve c Λ p.1 := hpC.2
  have hp_eq : p = (p.1, vCurve c Λ p.1) := Prod.ext rfl hp2
  have huabs_pos : 0 < |p.1| := abs_pos.mpr hu0.ne
  have huM : |p.1| ≤ M := by
    rw [abs_of_neg hu0]
    linarith [hpC.1.1, huIn.1]
  have hrpow_le : ∀ {K e : ℝ}, 0 < e → M ≤ K ^ (1 / e) → 0 < K → |p.1| ^ e ≤ K := by
    intro K e he hMK hK
    have h1 : |p.1| ≤ K ^ (1 / e) := huM.trans hMK
    calc
      |p.1| ^ e ≤ (K ^ (1 / e)) ^ e := Real.rpow_le_rpow (abs_nonneg _) h1 he.le
      _ = K := by rw [← Real.rpow_mul hK.le, one_div_mul_cancel he.ne', Real.rpow_one]
  have hA4 : |p.1| ^ (2 - alphaC c) ≤ 1 / (4 * A) := by
    rw [hαeq]
    have hle : M ≤ b₁ := min_le_left b₁ _
    exact hrpow_le hα₀ hle (by positivity)
  have hA1 : |p.1| ^ (2 - alphaC c) ≤ 1 / A :=
    hA4.trans (one_div_le_one_div_of_le hA (by linarith))
  have hdom : |p.1| ^ (2 - alphaC c) ≤ (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| := by
    rw [hαeq]
    have hle : M ≤ b₃ := (min_le_right b₁ (min b₃ (min b₄ b₅))).trans
      (min_le_left b₃ (min b₄ b₅))
    exact hrpow_le hα₀ hle (by positivity)
  have hC1s : |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / (4 * C₁) := by
    rw [hαeq]
    have hle : M ≤ b₄ := (min_le_right b₁ (min b₃ (min b₄ b₅))).trans
      ((min_le_right b₃ (min b₄ b₅)).trans (min_le_left b₄ b₅))
    have hle' : M ≤ (1 / (4 * C₁)) ^ (1 / ((2 - α₀) / 2)) := by
      convert hle using 2; field_simp [hα₀.ne']
    exact hrpow_le (by positivity) hle' (by positivity)
  have hC2s : |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / (2 * C₂) := by
    rw [hαeq]
    have hle : M ≤ b₅ := (min_le_right b₁ (min b₃ (min b₄ b₅))).trans
      ((min_le_right b₃ (min b₄ b₅)).trans (min_le_right b₄ b₅))
    have hle' : M ≤ (1 / (2 * C₂)) ^ (1 / ((2 - α₀) / 2)) := by
      convert hle using 2; field_simp [hα₀.ne']
    exact hrpow_le (by positivity) hle' (by positivity)
  obtain ⟨_, _, _, _, _, _, hdvr_err, hgam_err⟩ := hdata p hp
  have hdvr_pos : 0 < partialV D r p := by
    have hle : A * |p.1| ^ (2 - alphaC c) ≤ 1 / 4 := by
      calc
        A * |p.1| ^ (2 - alphaC c) ≤ A * (1 / (4 * A)) :=
          mul_le_mul_of_nonneg_left hA4 hA.le
        _ = 1 / 4 := by field_simp [hA.ne']
    linarith [(abs_le.mp hdvr_err).1]
  have hγpos : 0 < Ω2 p / partialV D r p := div_pos (hΩpos p hp) hdvr_pos
  have hgam_eq := gammaA_on_curveC hcne hΛ hu0
  have hgam_pos : 0 < gammaA c Λ p := by
    rw [hp_eq, hgam_eq.2]
    exact mul_pos (div_pos (by norm_num) hL) (Real.rpow_pos_of_pos huabs_pos _)
  have hlog_eq : Real.log (gammaA c Λ p) =
      Real.log 2 - 2 * c ^ 2 * Real.log (4 * Real.sqrt (p.2 / p.1)) := by
    rw [hp2]
    conv_lhs => rw [hp_eq, hgam_eq.2]
    exact (curveC_log_gamma_exact hc2 hΛ hu0).symm
  have hlog_err : |Real.log (Ω2 p / partialV D r p / gammaA c Λ p)| ≤ A * |p.1| ^ (2 - alphaC c) := by
    rw [Real.log_div hγpos.ne' hgam_pos.ne', hlog_eq]
    exact hgam_err
  have hlog_le_one : |Real.log (Ω2 p / partialV D r p / gammaA c Λ p)| ≤ 1 := by
    refine hlog_err.trans ?_
    calc
      A * |p.1| ^ (2 - alphaC c) ≤ A * (1 / A) := mul_le_mul_of_nonneg_left hA1 hA.le
      _ = 1 := by field_simp [hA.ne']
  have hexp_bound : |Ω2 p / partialV D r p / gammaA c Λ p - 1| ≤
      2 * A * |p.1| ^ (2 - alphaC c) := by
    have he := Real.abs_exp_sub_one_le hlog_le_one
    rw [Real.exp_log (div_pos hγpos hgam_pos)] at he
    linarith
  have hgam_disc_C1 : |Ω2 p / partialV D r p - gammaA c Λ p| ≤
      C₁ * |p.1| ^ (c ^ 2 + 2 - alphaC c) * |vCurve c Λ p.1| ^ (-c ^ 2) := by
    have hmul : |Ω2 p / partialV D r p - gammaA c Λ p| =
        gammaA c Λ p * |Ω2 p / partialV D r p / gammaA c Λ p - 1| := by
      calc
        |Ω2 p / partialV D r p - gammaA c Λ p|
            = |gammaA c Λ p * (Ω2 p / partialV D r p / gammaA c Λ p - 1)| := by
              congr 1; field_simp [hgam_pos.ne']
        _ = |gammaA c Λ p| * |Ω2 p / partialV D r p / gammaA c Λ p - 1| := abs_mul _ _
        _ = gammaA c Λ p * |Ω2 p / partialV D r p / gammaA c Λ p - 1| := by
              rw [abs_of_pos hgam_pos]
    rw [hmul, mul_comm (gammaA c Λ p)]
    have hstep := mul_le_mul_of_nonneg_right hexp_bound hgam_pos.le
    have hgam_p : gammaA c Λ p =
        (4 : ℝ) ^ (1 / 2 - 2 * c ^ 2) * |p.1| ^ (c ^ 2) * |vCurve c Λ p.1| ^ (-c ^ 2) := by
      conv_lhs => rw [hp_eq]
      exact hgam_eq.1
    have hexp_u : |p.1| ^ (2 - alphaC c) * |p.1| ^ (c ^ 2) = |p.1| ^ (c ^ 2 + 2 - alphaC c) := by
      rw [← Real.rpow_add huabs_pos]
      congr 1; ring
    have hC1_eq : C₁ = 2 * A * (4 : ℝ) ^ (1 / 2 - 2 * c ^ 2) := rfl
    calc
      |Ω2 p / partialV D r p / gammaA c Λ p - 1| * gammaA c Λ p
          ≤ (2 * A * |p.1| ^ (2 - alphaC c)) * gammaA c Λ p := hstep
      _ = (2 * A * |p.1| ^ (2 - alphaC c)) *
            ((4 : ℝ) ^ (1 / 2 - 2 * c ^ 2) * |p.1| ^ (c ^ 2) * |vCurve c Λ p.1| ^ (-c ^ 2)) := by
            rw [hgam_p]
      _ = (2 * A * (4 : ℝ) ^ (1 / 2 - 2 * c ^ 2)) *
            (|p.1| ^ (2 - alphaC c) * |p.1| ^ (c ^ 2)) * |vCurve c Λ p.1| ^ (-c ^ 2) := by ring
      _ = C₁ * |p.1| ^ (c ^ 2 + 2 - alphaC c) * |vCurve c Λ p.1| ^ (-c ^ 2) := by
          rw [hC1_eq, hexp_u]
  have hdvr_disc_C2 : |partialV D r p - dvRA c Λ p| ≤ C₂ * |p.1| ^ (2 - alphaC c) := by
    have hdvrC := dvRA_on_curveC hcne hΛ.ne hu0
    have htri : |partialV D r p - dvRA c Λ p| ≤
        |partialV D r p - 1 / 2| + |dvRA c Λ p - 1 / 2| := by
      have := abs_sub_le (partialV D r p) (1 / 2) (dvRA c Λ p)
      rwa [abs_sub_comm (1 / 2) (dvRA c Λ p)] at this
    have hdiff : |dvRA c Λ p - 1 / 2| = 1 / (2 * (c ^ 2 + 2)) * |p.1| ^ (2 - alphaC c) := by
      rw [hp_eq, hdvrC, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have hC2_eq : C₂ = A + 1 / (2 * (c ^ 2 + 2)) := rfl
    calc
      |partialV D r p - dvRA c Λ p| ≤ |partialV D r p - 1 / 2| + |dvRA c Λ p - 1 / 2| := htri
      _ ≤ A * |p.1| ^ (2 - alphaC c) +
          1 / (2 * (c ^ 2 + 2)) * |p.1| ^ (2 - alphaC c) := add_le_add hdvr_err hdiff.le
      _ = C₂ * |p.1| ^ (2 - alphaC c) := by rw [hC2_eq]; ring
  have hgam_disc : |Ω2 p / partialV D r p - gammaA c Λ p| ≤
      C * |p.1| ^ (c ^ 2 + 2 - alphaC c) * |vCurve c Λ p.1| ^ (-c ^ 2) := by
    refine hgam_disc_C1.trans ?_
    gcongr
    exact le_max_left _ _
  have hdvr_disc : |partialV D r p - dvRA c Λ p| ≤ C * |p.1| ^ (2 - alphaC c) := by
    refine hdvr_disc_C2.trans ?_
    gcongr
    exact le_max_right _ _
  refine ⟨hgam_disc, hdvr_disc, ?_, ?_, ?_⟩
  · intro δ₁ δ₂ _ _ ψ
    have hvc := xi_vCurve_neg_of_neg hcne hΛ hu0
    have hu_rec : uCurve c Λ (inverseVChart m (l94VChart m (vCurve c Λ p.1))) = p.1 := by
      rw [(l94Audit_chartInverse hm).2.2.1 _ hvc]
      exact Riid288.uCurve_vCurve hc2 hΛ hu0
    simp only [intervalIntegral.integral_same, hu_rec, add_zero]
    constructor <;> exact mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg _) _)
  · have hv_dom : |p.1| ^ 2 ≤ |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) := by
      rw [hp2, abs_vCurve_rpow_csq_mul hcne hΛ.ne hu0]
      have h2_eq : |p.1| ^ (2 : ℝ) = |p.1| ^ (2 - alphaC c) * |p.1| ^ (alphaC c) := by
        rw [← Real.rpow_add huabs_pos]
        congr 1; ring
      have h2_eq' : |p.1| ^ 2 = |p.1| ^ (2 - alphaC c) * |p.1| ^ (alphaC c) := by
        simpa using h2_eq
      rw [h2_eq']
      exact mul_le_mul_of_nonneg_right hdom (Real.rpow_nonneg huabs_pos.le _)
    have hden_pos : 0 < |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2 := by
      have hvpos : 0 < |p.2| := abs_pos.mpr (by rw [hp2]; exact (xi_vCurve_neg_of_neg hcne hΛ hu0).ne)
      positivity
    have hden_le : |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2 ≤
        2 * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2)) := by linarith
    have hinv_ge : (1 / 2) * |p.1| ^ (c ^ 2) * |vCurve c Λ p.1| ^ (-c ^ 2) ≤
        (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ := by
      have h1 : (2 * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2)))⁻¹ ≤
          (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ :=
        inv_anti₀ hden_pos hden_le
      have h2 : (2 * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2)))⁻¹ =
          (1 / 2) * |p.1| ^ (c ^ 2) * |vCurve c Λ p.1| ^ (-c ^ 2) := by
        rw [hp2, mul_inv, mul_inv, ← Real.rpow_neg (abs_nonneg _),
          ← Real.rpow_neg (abs_nonneg _), neg_neg]
        ring
      rwa [← h2]
    have hsplit : |p.1| ^ (c ^ 2 + 2 - alphaC c) =
        |p.1| ^ ((2 - alphaC c) / 2) * (|p.1| ^ ((2 - alphaC c) / 2) * |p.1| ^ (c ^ 2)) := by
      rw [← Real.rpow_add huabs_pos, ← Real.rpow_add huabs_pos]
      congr 1; ring
    have hcoef_le : C₁ * |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / 4 := by
      calc
        C₁ * |p.1| ^ ((2 - alphaC c) / 2) ≤ C₁ * (1 / (4 * C₁)) :=
          mul_le_mul_of_nonneg_left hC1s hC₁.le
        _ = 1 / 4 := by field_simp [hC₁.ne']
    calc
      |Ω2 p / partialV D r p - gammaA c Λ p|
          ≤ C₁ * |p.1| ^ (c ^ 2 + 2 - alphaC c) * |vCurve c Λ p.1| ^ (-c ^ 2) := hgam_disc_C1
      _ = (C₁ * |p.1| ^ ((2 - alphaC c) / 2)) * |p.1| ^ ((2 - alphaC c) / 2) *
            |p.1| ^ (c ^ 2) * |vCurve c Λ p.1| ^ (-c ^ 2) := by rw [hsplit]; ring
      _ ≤ (1 / 4) * |p.1| ^ ((2 - alphaC c) / 2) *
            |p.1| ^ (c ^ 2) * |vCurve c Λ p.1| ^ (-c ^ 2) := by
          gcongr
      _ = (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
            ((1 / 2) * |p.1| ^ (c ^ 2) * |vCurve c Λ p.1| ^ (-c ^ 2)) := by ring
      _ ≤ (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ := by
          gcongr
  · have hsplit : |p.1| ^ (2 - alphaC c) =
        |p.1| ^ ((2 - alphaC c) / 2) * |p.1| ^ ((2 - alphaC c) / 2) := by
      rw [← Real.rpow_add huabs_pos]
      congr 1; ring
    have hcoef_le : C₂ * |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / 2 := by
      calc
        C₂ * |p.1| ^ ((2 - alphaC c) / 2) ≤ C₂ * (1 / (2 * C₂)) :=
          mul_le_mul_of_nonneg_left hC2s hC₂.le
        _ = 1 / 2 := by field_simp [hC₂.ne']
    have hbr_ge : 1 ≤ 1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2) := by
      have : 0 ≤ |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2) := by positivity
      linarith
    calc
      |partialV D r p - dvRA c Λ p| ≤ C₂ * |p.1| ^ (2 - alphaC c) := hdvr_disc_C2
      _ = (C₂ * |p.1| ^ ((2 - alphaC c) / 2)) * |p.1| ^ ((2 - alphaC c) / 2) := by
          rw [hsplit]; ring
      _ ≤ (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) := by gcongr
      _ ≤ (1 / 2) * |p.1| ^ ((2 - alphaC c) / 2) *
            (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hbr_ge (by positivity)

end CriticalCollapse.NonColl
