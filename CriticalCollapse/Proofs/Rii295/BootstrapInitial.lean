module

public import Mathlib
public import CriticalCollapse.Section3.AlphaC
public import CriticalCollapse.Section3.ZC
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.CurveC
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.RegionIIRect
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.ThetaA
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Proofs.Rii153.Estimate
public import CriticalCollapse.Proofs.ReadyC178.DvrA
public import CriticalCollapse.Proofs.Mixed204.ExpFactor
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

/-!
# Bootstrap setup and initial validity on `𝒞` in `ℛ^II`

Graph node `P:main-proposition-region-ii#bootstrap-setup-and-initial-II`
(`source/amendments/main-2026-12-04.tex`, L.1533–1543).

Reuses frozen Section 4 carriers (`regionII`, `regionIIV`, `regionIIRect`, `coordV`, `curveC`,
`vCurve`, `uCurve`, `gammaA`, `dvRA`, `thetaA`, `phiA`, `HasCurveCData`) and landed theorems
`Riid288.mainPropositionRegionII_dataOnCurveC`, `Rii153.approxGammaAEstimate`,
`ReadyC178.dvrADefinition_root`, and `Mixed204.uCurve_eq_curveU`.

Establishes:
1. Exact simplification of `gammaA` and `dvRA` on `𝒞`;
2. The initial discrepancy bounds on `𝒞`:
   `|γ - γ_a| ≲ |u|^{c² + 2 - α} |v_𝒞(u)|^{-c²}` and `|∂_v r - (∂_v r)_a| ≲ |u|^{2 - α}`;
3. Validity of all four bootstrap inequalities `(A1 II)`–`(A4 II)` on `𝒞` with improved
   constants (strictly `< 1`, explicitly `≤ 1/2` times the bootstrap RHS) for `|u_in|`
   sufficiently small in terms of `n, Λ`.
-/

namespace CriticalCollapse.Rii295

open Set MeasureTheory

private lemma vCurve_neg_bt {c Λ u : ℝ} (hΛ : Λ < 0) (hu : u < 0) : vCurve c Λ u < 0 := by
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  unfold vCurve
  exact neg_neg_of_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))

/-- Exact value of `|v_𝒞(u)|^{-c²}` on `u < 0` (`c ≠ 0`):
`|v_𝒞(u)|^{-c²} = 4^{2c² + 1/2} |Λ|^{-1} |u|^{-c² - α}`. -/
lemma abs_vCurve_rpow_neg_csq {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0) (hu : u < 0) :
    |vCurve c Λ u| ^ (-c ^ 2) =
      (4 : ℝ) ^ (2 * c ^ 2 + 1 / 2) * |Λ|⁻¹ * |u| ^ (-c ^ 2 - alphaC c) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hL : 0 < |Λ| := abs_pos.mpr hΛ
  have huabs : 0 < |u| := abs_pos.mpr hu.ne
  have hvabs : |vCurve c Λ u| =
      (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2) := by
    unfold vCurve
    rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [hvabs, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _))
      (Real.rpow_nonneg huabs.le _),
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← Real.rpow_mul hL.le,
    ← Real.rpow_mul huabs.le,
    show zC c * (-c ^ 2) = 2 * c ^ 2 + 1 / 2 by unfold zC; field_simp [hc2.ne']; ring,
    show 1 / c ^ 2 * (-c ^ 2) = -1 by field_simp [hc2.ne'],
    show (1 + alphaC c / c ^ 2) * (-c ^ 2) = -c ^ 2 - alphaC c by field_simp [hc2.ne']; ring,
    Real.rpow_neg_one]

/-- Exact value of `|v_𝒞(u)|^{c²} |u|^{-c²}` on `u < 0` (`c ≠ 0`):
`|v_𝒞(u)|^{c²} |u|^{-c²} = 4^{-2c² - 1/2} |Λ| |u|^α`. -/
lemma abs_vCurve_rpow_csq_mul {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0) (hu : u < 0) :
    |vCurve c Λ u| ^ (c ^ 2) * |u| ^ (-c ^ 2) =
      (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| * |u| ^ (alphaC c) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hL : 0 < |Λ| := abs_pos.mpr hΛ
  have huabs : 0 < |u| := abs_pos.mpr hu.ne
  have hvabs : |vCurve c Λ u| =
      (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2) := by
    unfold vCurve
    rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [hvabs, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _))
      (Real.rpow_nonneg huabs.le _),
    Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← Real.rpow_mul hL.le,
    ← Real.rpow_mul huabs.le,
    show zC c * c ^ 2 = -2 * c ^ 2 - 1 / 2 by unfold zC; field_simp [hc2.ne'],
    show 1 / c ^ 2 * c ^ 2 = 1 by field_simp [hc2.ne'],
    show (1 + alphaC c / c ^ 2) * c ^ 2 = c ^ 2 + alphaC c by field_simp [hc2.ne'],
    Real.rpow_one, mul_assoc, mul_assoc, ← Real.rpow_add huabs,
    show c ^ 2 + alphaC c + -c ^ 2 = alphaC c by ring]
  ring

/-- Exact formula for `gammaA` on the matching curve `𝒞` (`u < 0`, `c ≠ 0`, `Λ < 0`):
`γ_a(u, v_𝒞(u)) = 4^{1/2 - 2c²} |u|^{c²} |v_𝒞(u)|^{-c²} = 4 |Λ|⁻¹ |u|^{-α}`. -/
lemma gammaA_on_curveC {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0) (hu : u < 0) :
    gammaA c Λ (u, vCurve c Λ u) =
      (4 : ℝ) ^ (1 / 2 - 2 * c ^ 2) * |u| ^ (c ^ 2) * |vCurve c Λ u| ^ (-c ^ 2) ∧
    gammaA c Λ (u, vCurve c Λ u) = 4 * |Λ|⁻¹ * |u| ^ (-alphaC c) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have huabs : 0 < |u| := abs_pos.mpr hu.ne
  have hvneg : vCurve c Λ u < 0 := vCurve_neg_bt hΛ hu
  have huc : uCurve c Λ (vCurve c Λ u) = u := Riid288.uCurve_vCurve hc2 hΛ hu
  have hgam : gammaA c Λ (u, vCurve c Λ u) =
      ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * (|vCurve c Λ u| ^ (c ^ 2) / |u| ^ (c ^ 2)))⁻¹ := by
    unfold gammaA
    rw [huc, sub_self, zero_div, Real.exp_zero, mul_one, intervalIntegral.integral_same,
      mul_zero, sub_zero]
  have h1 : gammaA c Λ (u, vCurve c Λ u) =
      (4 : ℝ) ^ (1 / 2 - 2 * c ^ 2) * |u| ^ (c ^ 2) * |vCurve c Λ u| ^ (-c ^ 2) := by
    rw [hgam, mul_inv, inv_div, ← Real.rpow_neg (by norm_num),
      div_eq_mul_inv (|u| ^ c ^ 2), ← Real.rpow_neg (abs_nonneg (vCurve c Λ u)),
      show -(2 * c ^ 2 - 1 / 2) = 1 / 2 - 2 * c ^ 2 by ring]
    ring
  have h2 : gammaA c Λ (u, vCurve c Λ u) = 4 * |Λ|⁻¹ * |u| ^ (-alphaC c) := by
    rw [h1, abs_vCurve_rpow_neg_csq hc hΛ.ne hu]
    have h4 : (4 : ℝ) ^ (1 / 2 - 2 * c ^ 2) * (4 : ℝ) ^ (2 * c ^ 2 + 1 / 2) = 4 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
        show 1 / 2 - 2 * c ^ 2 + (2 * c ^ 2 + 1 / 2) = 1 by ring, Real.rpow_one]
    have hu_pow : |u| ^ (c ^ 2) * |u| ^ (-c ^ 2 - alphaC c) = |u| ^ (-alphaC c) := by
      rw [← Real.rpow_add huabs]
      congr 1; ring
    calc
      (4 : ℝ) ^ (1 / 2 - 2 * c ^ 2) * |u| ^ (c ^ 2) *
          ((4 : ℝ) ^ (2 * c ^ 2 + 1 / 2) * |Λ|⁻¹ * |u| ^ (-c ^ 2 - alphaC c))
          = ((4 : ℝ) ^ (1 / 2 - 2 * c ^ 2) * (4 : ℝ) ^ (2 * c ^ 2 + 1 / 2)) *
              |Λ|⁻¹ * (|u| ^ (c ^ 2) * |u| ^ (-c ^ 2 - alphaC c)) := by ring
      _ = 4 * |Λ|⁻¹ * |u| ^ (-alphaC c) := by rw [h4, hu_pow]
  exact ⟨h1, h2⟩

/-- Exact formula for `(∂_v r)_a` on the matching curve `𝒞` (`u < 0`, `c ≠ 0`, `Λ ≠ 0`):
`(∂_v r)_a(u, v_𝒞(u)) = 1/2 + 1/(2(c² + 2)) * |u|^{2 - α}`. -/
lemma dvRA_on_curveC {c Λ u : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0) (hu : u < 0) :
    dvRA c Λ (u, vCurve c Λ u) = 1 / 2 + 1 / (2 * (c ^ 2 + 2)) * |u| ^ (2 - alphaC c) := by
  have huabs : 0 < |u| := abs_pos.mpr hu.ne
  have hL : 0 < |Λ| := abs_pos.mpr hΛ
  unfold dvRA
  rw [abs_vCurve_rpow_neg_csq hc hΛ hu]
  have h4 : (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (4 : ℝ) ^ (2 * c ^ 2 + 1 / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hu_pow : |u| ^ (-c ^ 2 - alphaC c) * |u| ^ (c ^ 2 + 2) = |u| ^ (2 - alphaC c) := by
    rw [← Real.rpow_add huabs]
    congr 1; ring
  calc
    1 / 2 + 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) *
        ((4 : ℝ) ^ (2 * c ^ 2 + 1 / 2) * |Λ|⁻¹ * |u| ^ (-c ^ 2 - alphaC c)) *
        |u| ^ (c ^ 2 + 2)
        = 1 / 2 + (1 / (2 * (c ^ 2 + 2))) *
            ((4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (4 : ℝ) ^ (2 * c ^ 2 + 1 / 2)) *
            (|Λ| * |Λ|⁻¹) * (|u| ^ (-c ^ 2 - alphaC c) * |u| ^ (c ^ 2 + 2)) := by
          field_simp
    _ = 1 / 2 + 1 / (2 * (c ^ 2 + 2)) * |u| ^ (2 - alphaC c) := by
        rw [h4, mul_inv_cancel₀ hL.ne', hu_pow, mul_one, mul_one]

/-- On the matching curve `𝒞`, the `u`-coordinate of `𝒞` at `V = coordV n (v_𝒞(u))` recovers `u`:
`u_𝒞(-|V(v_𝒞(u))|^{2n}) = u` for `n ≥ 1`, `c ≠ 0`, `Λ < 0`, `u < 0`. -/
lemma uCurve_coordV_vCurve {n : ℕ} (hn : 1 ≤ n) {c Λ u : ℝ} (hc : c ≠ 0)
    (hΛ : Λ < 0) (hu : u < 0) :
    uCurve c Λ (-|coordV n (vCurve c Λ u)| ^ (2 * n)) = u := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hvneg : vCurve c Λ u < 0 := vCurve_neg_bt hΛ hu
  have hV : -|coordV n (vCurve c Λ u)| ^ (2 * n) = vCurve c Λ u := by
    unfold coordV
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    have hexp : 1 / (2 * (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp [hn0.ne']
    rw [hexp, Real.rpow_one, abs_of_neg hvneg, neg_neg]
  rw [hV]
  exact Riid288.uCurve_vCurve hc2 hΛ hu

/-- Graph node `P:main-proposition-region-ii#bootstrap-setup-and-initial-II`
(arXiv v1 L.1592–1602), conditional on a curve-`𝒞` data trace `(Ω², r, φ)` on any domain `D`
containing `𝒞`:
1. On `𝒞`, the initial discrepancy bounds `|γ - γ_a| ≤ C |u|^{c² + 2 - α} |v_𝒞(u)|^{-c²}`
   and `|∂_v r - (∂_v r)_a| ≤ C |u|^{2 - α}` hold;
2. For `|u_in|` sufficiently small in terms of `n, Λ, A`, all four bootstrap bounds
   `(A1 II)`–`(A4 II)` hold initially on `𝒞` with improved factor `1/2 < 1`, for every
   `δ₁ > 2 - α` and `δ₂ > 0`. -/
theorem bootstrapSetupAndInitialII_of_curveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        HasCurveCData c Λ uIn D A Ω2 r φ →
        (∀ p ∈ curveC c Λ uIn, 0 < Ω2 p) →
        ∀ p ∈ curveC c Λ uIn,
          let α := alphaC c
          let γ := Ω2 p / partialV D r p
          let VC : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
          let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
          -- Discrepancy bounds on `𝒞` (arXiv v1 L.1601)
          |γ - gammaA c Λ p| ≤ C * |p.1| ^ (c ^ 2 + 2 - α) * |vCurve c Λ p.1| ^ (-c ^ 2) ∧
          |partialV D r p - dvRA c Λ p| ≤ C * |p.1| ^ (2 - α) ∧
          -- Improved initial validity of `(A1 II)`–`(A4 II)` on `𝒞` (factor `1/2`)
          (∀ δ₁ δ₂ : ℝ, 2 - α < δ₁ → 0 < δ₂ →
            ∀ ψ : ℝ × ℝ → ℝ,
              let E := regionIIRect n c Λ uIn p.1 (VC p.1)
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
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * (n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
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
  let b₂ : ℝ := (1 / A) ^ (1 / (2 - α₀))
  let b₃ : ℝ := ((4 : ℝ) ^ (-2 * q - 1 / 2) * |Λ|) ^ (1 / (2 - α₀))
  let b₄ : ℝ := (1 / (4 * C₁)) ^ (2 / (2 - α₀))
  let b₅ : ℝ := (1 / (2 * C₂)) ^ (2 / (2 - α₀))
  have hb₁ : 0 < b₁ := Real.rpow_pos_of_pos (by positivity) _
  have hb₂ : 0 < b₂ := Real.rpow_pos_of_pos (by positivity) _
  have hb₃ : 0 < b₃ := Real.rpow_pos_of_pos (by positivity) _
  have hb₄ : 0 < b₄ := Real.rpow_pos_of_pos (by positivity) _
  have hb₅ : 0 < b₅ := Real.rpow_pos_of_pos (by positivity) _
  let M : ℝ := min (min b₁ b₂) (min b₃ (min b₄ b₅))
  have hM : 0 < M := lt_min (lt_min hb₁ hb₂) (lt_min hb₃ (lt_min hb₄ hb₅))
  refine ⟨M, hM, C, hC, ?_⟩
  intro c hcn uIn huIn D Ω2 r φ hdata hΩpos p hp
  have hc2 : 0 < c ^ 2 := hcn ▸ hq
  have hcne : c ≠ 0 := by intro h; simp [h] at hc2
  have hαeq : alphaC c = α₀ := by unfold alphaC; rw [hcn]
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
    have hle : M ≤ b₁ := (min_le_left (min b₁ b₂) (min b₃ (min b₄ b₅))).trans (min_le_left b₁ b₂)
    exact hrpow_le hα₀ hle (by positivity)
  have hA1 : |p.1| ^ (2 - alphaC c) ≤ 1 / A := by
    rw [hαeq]
    have hle : M ≤ b₂ := (min_le_left (min b₁ b₂) (min b₃ (min b₄ b₅))).trans (min_le_right b₁ b₂)
    exact hrpow_le hα₀ hle (by positivity)
  have hdom : |p.1| ^ (2 - alphaC c) ≤ (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| := by
    rw [hαeq, hcn]
    have hle : M ≤ b₃ := (min_le_right (min b₁ b₂) (min b₃ (min b₄ b₅))).trans
      (min_le_left b₃ (min b₄ b₅))
    exact hrpow_le hα₀ hle (by positivity)
  have hC1s : |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / (4 * C₁) := by
    rw [hαeq]
    have hle : M ≤ b₄ := (min_le_right (min b₁ b₂) (min b₃ (min b₄ b₅))).trans
      ((min_le_right b₃ (min b₄ b₅)).trans (min_le_left b₄ b₅))
    have hle' : M ≤ (1 / (4 * C₁)) ^ (1 / ((2 - α₀) / 2)) := by
      convert hle using 2; field_simp [hα₀.ne']
    exact hrpow_le (by positivity) hle' (by positivity)
  have hC2s : |p.1| ^ ((2 - alphaC c) / 2) ≤ 1 / (2 * C₂) := by
    rw [hαeq]
    have hle : M ≤ b₅ := (min_le_right (min b₁ b₂) (min b₃ (min b₄ b₅))).trans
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
    rw [hp_eq, hgam_eq.2, ← Real.log_exp (Real.log 2 - _)]
    congr 1
    have hvneg : vCurve c Λ p.1 < 0 := vCurve_neg_bt hΛ hu0
    have hposR : 0 < vCurve c Λ p.1 / p.1 := div_pos_of_neg_of_neg hvneg hu0
    have harg : 0 < 4 * Real.sqrt (vCurve c Λ p.1 / p.1) := by positivity
    rw [Real.exp_sub, Real.exp_log (by norm_num),
      show 2 * c ^ 2 * Real.log (4 * Real.sqrt (vCurve c Λ p.1 / p.1)) =
        Real.log ((4 * Real.sqrt (vCurve c Λ p.1 / p.1)) ^ (2 * c ^ 2)) from
        (Real.log_rpow harg _).symm,
      Real.exp_log (Real.rpow_pos_of_pos harg _), Real.sqrt_eq_rpow,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hposR.le _),
      ← Real.rpow_mul hposR.le, show (1 / 2 : ℝ) * (2 * c ^ 2) = c ^ 2 by ring]
    have hratio : vCurve c Λ p.1 / p.1 =
        (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (alphaC c / c ^ 2) := by
      have hK : vCurve c Λ p.1 =
          -((4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |p.1| ^ (1 + alphaC c / c ^ 2)) := rfl
      have hexp : |p.1| ^ (1 + alphaC c / c ^ 2) = |p.1| * |p.1| ^ (alphaC c / c ^ 2) := by
        rw [add_comm, Real.rpow_add_one huabs_pos.ne']
        ring
      have huneg : p.1⁻¹ = (-|p.1|)⁻¹ := by rw [abs_of_neg hu0]; ring
      rw [hK, hexp, div_eq_mul_inv, huneg]
      field_simp [huabs_pos.ne']
    rw [hratio, Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg hL.le _)) (Real.rpow_nonneg huabs_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_mul hL.le,
      ← Real.rpow_mul huabs_pos.le,
      show zC c * c ^ 2 = -2 * c ^ 2 - 1 / 2 by unfold zC; field_simp [hc2.ne'],
      show 1 / c ^ 2 * c ^ 2 = 1 by field_simp [hc2.ne'],
      show alphaC c / c ^ 2 * c ^ 2 = alphaC c by field_simp [hc2.ne'],
      Real.rpow_one]
    have h4 : (4 : ℝ) ^ (2 * c ^ 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) = (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; congr 1; ring
    have h4half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hcalc : (4 : ℝ) ^ (2 * c ^ 2) * ((4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| * |p.1| ^ alphaC c) =
        (1 / 2) * |Λ| * |p.1| ^ alphaC c := by
      calc
        (4 : ℝ) ^ (2 * c ^ 2) * ((4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * |Λ| * |p.1| ^ alphaC c)
            = ((4 : ℝ) ^ (2 * c ^ 2) * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2)) * |Λ| *
                |p.1| ^ alphaC c := by ring
        _ = (1 / 2) * |Λ| * |p.1| ^ alphaC c := by rw [h4, h4half]
    rw [hcalc, Real.rpow_neg huabs_pos.le]
    field_simp [hL.ne', (Real.rpow_pos_of_pos huabs_pos (alphaC c)).ne']
    ring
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
    have hC1_eq : C₁ = 2 * A * (4 : ℝ) ^ (1 / 2 - 2 * c ^ 2) := by
      dsimp [C₁]; rw [hcn]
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
    have hC2_eq : C₂ = A + 1 / (2 * (c ^ 2 + 2)) := by
      dsimp [C₂]; rw [hcn]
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
    have hu_rec : uCurve c Λ (-|coordV n (vCurve c Λ p.1)| ^ (2 * n)) = p.1 :=
      uCurve_coordV_vCurve (by omega) hcne hΛ hu0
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
      have hvpos : 0 < |p.2| := abs_pos.mpr (by rw [hp2]; exact (vCurve_neg_bt hΛ hu0).ne)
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

/-- Graph node `P:main-proposition-region-ii#bootstrap-setup-and-initial-II`
(arXiv v1 L.1592–1602), unconditional Region I instantiation using landed
`P:main-proposition-region-ii#data-on-curve-C` (`Riid288.mainPropositionRegionII_dataOnCurveC`):
with `U > 0, C > 0` depending only on `n, Λ`, for every `c` with `c² = (2n - 1)/(2n)` and
every `u_in ∈ [-U, 0)`, the `C^∞` Region I solution `(Ω², r, φ)` satisfies the initial
discrepancy bounds on `𝒞` and all four bootstrap bounds `(A1 II)`–`(A4 II)` on `𝒞` with
improved factor `1/2 < 1` for every `δ₁ > 2 - α`, `δ₂ > 0`. -/
theorem bootstrapSetupAndInitialII (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let α := alphaC c
        let γ := fun p => Ω2 p / partialV RI r p
        let VC : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
        let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω2 r φ) ∧
        HasCenterData RI (phiCenterLog c) Ω2 r φ ∧
        HasCurveCData c Λ uIn RI C Ω2 r φ ∧
        ∀ p ∈ curveC c Λ uIn,
          |γ p - gammaA c Λ p| ≤ C * |p.1| ^ (c ^ 2 + 2 - α) * |vCurve c Λ p.1| ^ (-c ^ 2) ∧
          |partialV RI r p - dvRA c Λ p| ≤ C * |p.1| ^ (2 - α) ∧
          (∀ δ₁ δ₂ : ℝ, 2 - α < δ₁ → 0 < δ₂ →
            ∀ ψ : ℝ × ℝ → ℝ,
              let E := regionIIRect n c Λ uIn p.1 (VC p.1)
              let eU := partialU E ψ
              let eV := partialV E ψ
              ((∫ W in VC p.1..VC p.1, eV (p.1, W) ^ 2) +
                (∫ u' in p.1..uCV (VC p.1), ∫ W in VC u'..VC p.1, |u'|⁻¹ * eV (u', W) ^ 2) ≤
                (1 / 2) * |p.1| ^ δ₁) ∧
              ((∫ u' in p.1..uCV (VC p.1), |u'| ^ (c ^ 2) * eU (u', VC p.1) ^ 2) ≤
                (1 / 2) * |p.1| ^ δ₂)) ∧
          |γ p - gammaA c Λ p| ≤ (1 / 2) * |p.1| ^ ((2 - α) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
          |partialV RI r p - dvRA c Λ p| ≤ (1 / 2) * |p.1| ^ ((2 - α) / 2) *
            (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * (n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq1 : 3 / 4 ≤ q := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hq2 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  let cPos := Real.sqrt q
  let cNeg := -Real.sqrt q
  have hcPos : cPos ^ 2 = q := Real.sq_sqrt (by linarith)
  have hcNeg : cNeg ^ 2 = q := by dsimp [cNeg]; rw [neg_sq]; exact hcPos
  obtain ⟨U₁, hU₁, A₁, hA₁, hD₁⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC Λ hΛ cPos (hcPos ▸ hq1) (hcPos ▸ hq2)
  obtain ⟨U₂, hU₂, A₂, hA₂, hD₂⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC Λ hΛ cNeg (hcNeg ▸ hq1) (hcNeg ▸ hq2)
  let A := max A₁ A₂
  have hA : 0 < A := lt_max_of_lt_left hA₁
  obtain ⟨U₀, hU₀, C₀, hC₀, hInit⟩ :=
    bootstrapSetupAndInitialII_of_curveData n hn Λ hΛ A hA
  let UB₁ := Riabc272.bootstrapThreshold Λ (cPos ^ 2) (Riid288.curveK cPos Λ)
  let UB₂ := Riabc272.bootstrapThreshold Λ (cNeg ^ 2) (Riid288.curveK cNeg Λ)
  have hUB₁ : 0 < UB₁ :=
    Riabc272.riaBc_threshold_positive hΛ (hcPos ▸ hq1) (hcPos ▸ hq2) (Riid288.curveK_pos cPos hΛ)
  have hUB₂ : 0 < UB₂ :=
    Riabc272.riaBc_threshold_positive hΛ (hcNeg ▸ hq1) (hcNeg ▸ hq2) (Riid288.curveK_pos cNeg hΛ)
  let U := min U₀ (min (min U₁ U₂) (min UB₁ UB₂))
  let C := max A C₀
  refine ⟨U, lt_min hU₀ (lt_min (lt_min hU₁ hU₂) (lt_min hUB₁ hUB₂)), C, lt_max_of_lt_left hA, ?_⟩
  intro c hcn uIn huIn
  have huIn₀ : uIn ∈ Ico (-U₀) 0 :=
    ⟨by linarith [huIn.1, min_le_left U₀ (min (min U₁ U₂) (min UB₁ UB₂))], huIn.2⟩
  have hsign : c = cPos ∨ c = cNeg := by
    have : c ^ 2 = cPos ^ 2 := by rw [hcn, hcPos]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  have hsol_ex : ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ uIn) Ω2 r φ) ∧
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ ∧
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ := by
    rcases hsign with rfl | rfl
    · have huIn₁ : uIn ∈ Ico (-U₁) 0 :=
        ⟨by linarith [huIn.1, min_le_right U₀ (min (min U₁ U₂) (min UB₁ UB₂)),
          min_le_left (min U₁ U₂) (min UB₁ UB₂), min_le_left U₁ U₂], huIn.2⟩
      obtain ⟨Ω2, r, φ, hsol, hctr, hdata⟩ := hD₁ uIn huIn₁
      refine ⟨Ω2, r, φ, hsol, hctr, fun p hp => ?_⟩
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hdata p hp
      have hle : A₁ ≤ A := le_max_left _ _
      exact ⟨c1.trans (by gcongr), c2.trans (by gcongr), c3.trans (by gcongr),
        c4.trans (by gcongr), c5.trans (by gcongr), c6.trans (by gcongr),
        c7.trans (by gcongr), c8.trans (by gcongr)⟩
    · have huIn₂ : uIn ∈ Ico (-U₂) 0 :=
        ⟨by linarith [huIn.1, min_le_right U₀ (min (min U₁ U₂) (min UB₁ UB₂)),
          min_le_left (min U₁ U₂) (min UB₁ UB₂), min_le_right U₁ U₂], huIn.2⟩
      obtain ⟨Ω2, r, φ, hsol, hctr, hdata⟩ := hD₂ uIn huIn₂
      refine ⟨Ω2, r, φ, hsol, hctr, fun p hp => ?_⟩
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hdata p hp
      have hle : A₂ ≤ A := le_max_right _ _
      exact ⟨c1.trans (by gcongr), c2.trans (by gcongr), c3.trans (by gcongr),
        c4.trans (by gcongr), c5.trans (by gcongr), c6.trans (by gcongr),
        c7.trans (by gcongr), c8.trans (by gcongr)⟩
  obtain ⟨Ω2, r, φ, hsol, hctr, hdata⟩ := hsol_ex
  have hdataC : HasCurveCData c Λ uIn (regionI c Λ uIn) C Ω2 r φ := by
    intro p hp
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hdata p hp
    have hle : A ≤ C := le_max_left _ _
    exact ⟨c1.trans (by gcongr), c2.trans (by gcongr), c3.trans (by gcongr),
      c4.trans (by gcongr), c5.trans (by gcongr), c6.trans (by gcongr),
      c7.trans (by gcongr), c8.trans (by gcongr)⟩
  have hΩpos : ∀ p ∈ curveC c Λ uIn, 0 < Ω2 p := by
    intro p hp
    have huInB : uIn ∈ Ico (-Riabc272.bootstrapThreshold Λ (c ^ 2) (Riid288.curveK c Λ)) 0 := by
      rcases hsign with rfl | rfl
      · exact ⟨by linarith [huIn.1, min_le_right U₀ (min (min U₁ U₂) (min UB₁ UB₂)),
          min_le_right (min U₁ U₂) (min UB₁ UB₂), min_le_left UB₁ UB₂], huIn.2⟩
      · exact ⟨by linarith [huIn.1, min_le_right U₀ (min (min U₁ U₂) (min UB₁ UB₂)),
          min_le_right (min U₁ U₂) (min UB₁ UB₂), min_le_right UB₁ UB₂], huIn.2⟩
    have hpRI : p ∈ regionI c Λ uIn :=
      (Riid288.curveC_mem_regionI hΛ (hcn ▸ hq1) (hcn ▸ hq2) huInB hp).2.2.2.2.2.2.1
    exact (hsol 2 le_rfl).2.2.2.2.2.1 p hpRI
  refine ⟨Ω2, r, φ, hsol, hctr, hdataC, fun p hp => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := hInit c hcn uIn huIn₀ (regionI c Λ uIn) Ω2 r φ hdata hΩpos p hp
  refine ⟨b1.trans (by gcongr; exact le_max_right _ _),
    b2.trans (by gcongr; exact le_max_right _ _), b3, b4, b5⟩

end CriticalCollapse.Rii295
