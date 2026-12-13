module

public import Mathlib
public import CriticalCollapse.Proofs.Duphia302.Regularity
public import CriticalCollapse.Proofs.Phias301.FaCancellation
public import CriticalCollapse.Proofs.Phia285.SourceTraces
public import CriticalCollapse.Proofs.Phia285.TraceExport
public import CriticalCollapse.Proofs.Rii283.CurveInputs
public import CriticalCollapse.Proofs.Rii283.ScalarRegularity

@[expose] public section

/-!
# Mixed-partial bound `|∂_v ∂_u φ_a| ≲ |u|^{-3/2} |v|^{-1/2}` on `ℛ^II`

First conclusion of graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic`
(`source/amendments/main-2026-12-04.tex`, L.1468).

Combines:
1. Schwarz symmetry of `φ_a` on `ℛ^II` (`phiA_mixed_partial_comm`);
2. the `#Fa-cancellation` bound (`Phias301.dvPhiALeadingAsymptotic_faCancellation_of_traces`);
3. the `#dv-phi-a-asymptotic` bound (`Phia285.dvPhiAAsymptotic_of_sourceTraces`).
-/

namespace CriticalCollapse.Duphia302

open Set

/-- Pointwise bound on `|∂_v ∂_u φ_a|` from mixed-partial symmetry, the `#Fa-cancellation`
inequality, and the leading `#dv-phi-a-asymptotic` expansion (arXiv v1 L.1527). -/
lemma mixed_partial_bound_of_fa_and_dv {c : ℝ} (hc1 : c ^ 2 < 1)
    {C_fc C_dv : ℝ} (hC_fc : 0 ≤ C_fc) (hC_dv : 0 ≤ C_dv)
    {R : Set (ℝ × ℝ)} {φa : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp1 : p.1 < 0) (hp2 : p.2 < 0) (habs1 : |p.1| ≤ 1)
    (hmix : partialV R (partialU R φa) p = partialU R (partialV R φa) p)
    (hfa : |2 * partialU R (partialV R φa) p +
        (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| ≤
      C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|))
    (hdv : ∃ e₃ : ℝ, |e₃| ≤ C_dv * |p.1| ^ (2 - alphaC c) ∧
      partialV R φa p = c / Real.sqrt (p.1 * p.2) * (1 + e₃)) :
    |partialV R (partialU R φa) p| ≤
      ((C_fc + 1) * (1 + C_dv) / 2) * (|p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
  have hu_pos : 0 < |p.1| := abs_pos.mpr hp1.ne
  have hv_pos : 0 < |p.2| := abs_pos.mpr hp2.ne
  have hβ : 0 < 2 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
  have hcoef : (-p.1 / 2)⁻¹ * (-(1 / 2)) = -(|p.1|⁻¹) := by
    rw [abs_of_neg hp1]
    field_simp [hp1.ne]
  have hpow_le : |p.1| ^ (1 - alphaC c) ≤ |p.1|⁻¹ := by
    rw [← Real.rpow_neg_one |p.1|]
    exact Real.rpow_le_rpow_of_exponent_ge hu_pos habs1 (by linarith)
  have h2duv : 2 * |partialU R (partialV R φa) p| ≤
      (C_fc + 1) * |p.1|⁻¹ * |partialV R φa p| := by
    have htri : |2 * partialU R (partialV R φa) p| ≤
        |2 * partialU R (partialV R φa) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| +
        |(-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| := by
      have heq : 2 * partialU R (partialV R φa) p =
          (2 * partialU R (partialV R φa) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p) -
            (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p := by ring
      calc |2 * partialU R (partialV R φa) p|
          = |(2 * partialU R (partialV R φa) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p) -
              (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| := congrArg abs heq
        _ ≤ _ := abs_sub _ _
    have hterm2 : |(-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| = |p.1|⁻¹ * |partialV R φa p| := by
      rw [hcoef, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hu_pos)]
    have hterm1 : C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) ≤
        C_fc * (|p.1|⁻¹ * |partialV R φa p|) := by
      gcongr
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    linarith
  obtain ⟨e₃, he₃, hdv_eq⟩ := hdv
  have h1e : |1 + e₃| ≤ 1 + C_dv := by
    have hw1 : |p.1| ^ (2 - alphaC c) ≤ 1 := Real.rpow_le_one (abs_nonneg _) habs1 hβ.le
    have he₃' : |e₃| ≤ C_dv := he₃.trans (mul_le_of_le_one_right hC_dv hw1)
    calc |1 + e₃| ≤ |1| + |e₃| := abs_add_le 1 e₃
      _ ≤ 1 + C_dv := by norm_num; exact he₃'
  have hc_abs : |c| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hc1.le).trans_eq Real.sqrt_one
  have hprod : p.1 * p.2 = |p.1| * |p.2| := by
    rw [abs_of_neg hp1, abs_of_neg hp2]; ring
  have hsqrt : Real.sqrt (p.1 * p.2) = |p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ) := by
    rw [hprod, Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hsqrt_pos : 0 < |p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ) := by positivity
  have hdv_bd : |partialV R φa p| ≤
      (1 + C_dv) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
    rw [hdv_eq, abs_mul, abs_div, hsqrt, abs_of_pos hsqrt_pos]
    have hfrac : |c| / (|p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ)) ≤
        |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)) := by
      have h1 : |c| / (|p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ)) ≤
          1 / (|p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ)) :=
        div_le_div_of_nonneg_right hc_abs hsqrt_pos.le
      refine h1.trans_eq ?_
      rw [Real.rpow_neg hu_pos.le, Real.rpow_neg hv_pos.le, one_div, mul_inv_rev, mul_comm]
    calc (|c| / (|p.1| ^ (1 / 2 : ℝ) * |p.2| ^ (1 / 2 : ℝ))) * |1 + e₃|
        ≤ (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) * (1 + C_dv) :=
          mul_le_mul hfrac h1e (abs_nonneg _) (by positivity)
      _ = (1 + C_dv) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by ring
  have hpow_u : |p.1|⁻¹ * |p.1| ^ (-(1 / 2 : ℝ)) = |p.1| ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hu_pos]
    congr 1
    ring
  rw [hmix]
  calc |partialU R (partialV R φa) p|
      ≤ ((C_fc + 1) * |p.1|⁻¹ * |partialV R φa p|) / 2 := by linarith
    _ ≤ ((C_fc + 1) * |p.1|⁻¹ *
          ((1 + C_dv) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))))) / 2 := by
        gcongr
    _ = ((C_fc + 1) * (1 + C_dv) / 2) *
          ((|p.1|⁻¹ * |p.1| ^ (-(1 / 2 : ℝ))) * |p.2| ^ (-(1 / 2 : ℝ))) := by ring
    _ = ((C_fc + 1) * (1 + C_dv) / 2) *
          (|p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by rw [hpow_u]

/-- Graph node `P:dv-phi-a-leading-asymptotic#du-phi-a-asymptotic` (arXiv v1 L.1527):
mixed-partial bound `|∂_v ∂_u φ_a| ≲ |u|^{-3/2} |v|^{-1/2}` on `ℛ^II` for arbitrary `C¹`/`C²`
traces `θ_𝒞, φ_𝒞` satisfying the `curveC` trace estimates with constant `A`. -/
theorem mixedPartialBound_of_sourceTraces
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
        ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) →
        ContDiffOn ℝ 2 φC (Ico uIn 0) →
        ∀ rC vrC fC : ℝ → ℝ,
        (∀ q ∈ curveC c Λ uIn,
          θC q.2 = Real.sqrt (rC q.2) * fC q.2 / vrC q.2 ∧
          |fC q.2 - c / (|q.2| + Real.sqrt (q.1 * q.2))| ≤ A * |q.1| ^ (1 - alphaC c) ∧
          |rC q.2 - (q.2 - q.1) / 2| ≤ A * |q.1| ^ 3 ∧
          |vrC q.2 - 1 / 2| ≤ A * |q.1| ^ (2 - alphaC c)) →
        let R := regionII c Λ uIn
        let φa := phiA c Λ θC φC
        ∀ p ∈ R,
          |partialV R (partialU R φa) p| ≤
            C * (|p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith only [hnR]) (by positivity)
  let c₀ := Real.sqrt q
  have hc₀ : 0 < c₀ := Real.sqrt_pos.2 hq
  have hcn₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq.le
  have hcnNeg : (-c₀) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by
    simpa only [neg_sq] using hcn₀
  obtain ⟨U_fc, hU_fc, C_fc, hC_fc, H_fc⟩ :=
    Phias301.dvPhiALeadingAsymptotic_faCancellation_of_traces n hn Λ hΛ
  obtain ⟨UP, hUP, CP, hCP, HP⟩ :=
    Phia285.dvPhiAAsymptotic_of_sourceTraces n hn Λ hΛ c₀ hc₀.ne' hcn₀ A hA
  obtain ⟨UN, hUN, CN, hCN, HN⟩ :=
    Phia285.dvPhiAAsymptotic_of_sourceTraces n hn Λ hΛ (-c₀) (neg_ne_zero.mpr hc₀.ne') hcnNeg A hA
  let C_dv := max CP CN
  have hC_dv : 0 < C_dv := hCP.trans_le (le_max_left _ _)
  let U := min 1 (min U_fc (min UP UN))
  let C := (C_fc + 1) * (1 + C_dv) / 2
  have hU : 0 < U := lt_min one_pos (lt_min hU_fc (lt_min hUP hUN))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hcn uIn huIn θC φC hθ hφ rC vrC fC hdata R φa p hp
  have hc1 : c ^ 2 < 1 := by rw [hcn]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hc0 : c ≠ 0 := by
    intro hz; rw [hz] at hcn
    have hq_pos : 0 < (2 * (n : ℝ) - 1) / (2 * n) := div_pos (by linarith only [hnR]) (by positivity)
    linarith [hcn, hq_pos]
  have hu_fc : uIn ∈ Ico (-U_fc) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_fc (min UP UN)), min_le_left U_fc (min UP UN)], huIn.2⟩
  have hfa := (H_fc c hcn uIn hu_fc θC φC hθ (hφ.of_le (by norm_num)) p hp).2.2
  have hmix := phiA_mixed_partial_comm hc0 hc1 hΛ huIn.2 θC φC hθ hφ hp
  have habs1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith [hp.1, huIn.1, min_le_left 1 (min U_fc (min UP UN))]
  have hdv : ∃ e₃ : ℝ, |e₃| ≤ C_dv * |p.1| ^ (2 - alphaC c) ∧
      partialV R φa p = c / Real.sqrt (p.1 * p.2) * (1 + e₃) := by
    have hsign : c = c₀ ∨ c = -c₀ := by
      rcases le_or_gt 0 c with hc | hc
      · left; nlinarith only [hcn, hcn₀, hc, hc₀]
      · right; nlinarith only [hcn, hcn₀, hc, hc₀]
    rcases hsign with rfl | rfl
    · have huP : uIn ∈ Ico (-UP) 0 :=
        ⟨by linarith [huIn.1, min_le_right 1 (min U_fc (min UP UN)),
          min_le_right U_fc (min UP UN), min_le_left UP UN], huIn.2⟩
      obtain ⟨_, _, e₃, _, _, he₃, _, _, hl, _⟩ :=
        HP uIn huP θC φC hθ (hφ.of_le (by norm_num)) rC vrC fC hdata p hp
      exact ⟨e₃, he₃.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)), hl⟩
    · have huN : uIn ∈ Ico (-UN) 0 :=
        ⟨by linarith [huIn.1, min_le_right 1 (min U_fc (min UP UN)),
          min_le_right U_fc (min UP UN), min_le_right UP UN], huIn.2⟩
      obtain ⟨_, _, e₃, _, _, he₃, _, _, hl, _⟩ :=
        HN uIn huN θC φC hθ (hφ.of_le (by norm_num)) rC vrC fC hdata p hp
      exact ⟨e₃, he₃.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)), hl⟩
  exact mixed_partial_bound_of_fa_and_dv hc1 hC_fc.le hC_dv.le hp.2.1 hp.2.2.2 habs1 hmix hfa hdv

end CriticalCollapse.Duphia302
