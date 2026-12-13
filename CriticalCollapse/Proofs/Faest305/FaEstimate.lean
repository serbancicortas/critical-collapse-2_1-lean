module

public import Mathlib
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Rii283.CurveInputs
public import CriticalCollapse.Proofs.Phia285.TraceExport
public import CriticalCollapse.Proofs.Phias301.FaCancellation
public import CriticalCollapse.Proofs.Duphia302.Main

@[expose] public section

/-!
# Error estimate `F_a` in `ℛ^II`

Graph node `P:dv-phi-a-leading-asymptotic#Fa-estimate`
(`source/amendments/main-2026-12-04.tex`, L.1451–1454, L.1469–1472).

Establishes all three displayed bounds for
`F_a(u, v) = 2 ∂_u ∂_v φ_a + r_a⁻¹ (∂_u r)_a ∂_v φ_a + r_a⁻¹ (∂_v r)_a ∂_u φ_a`
on `ℛ^II = regionII c Λ uIn`:
1. `|F_a| ≲ |u|^{1 - α} |(∂_v φ)_a| + |u|⁻¹ (∂_v r)_a |(∂_u φ)_a|`
2. `|F_a| ≲ |u|^{1/2 - α} |v|^{-1/2} + |u|^{c²} |v|^{-c²}`
3. `|F_a| ≲ |u|^{1/2 - α} |V|^{-n} + |u|^{c²} |V|^{-2n + 1}`

Instantiates:
- `#Fa-cancellation` (`Phias301.dvPhiALeadingAsymptotic_faCancellation_of_traces`)
- `#dv-phi-a-asymptotic` (`Phia285.dvPhiAAsymptotic_of_sourceTraces` /
  `Phia285.dvPhiALeadingAsymptotic_dvPhiAAsymptotic_sourceTraces`)
- `#du-phi-a-asymptotic` (`Duphia302.dvPhiALeadingAsymptotic_duPhiAAsymptotic` /
  `Duphia302.dvPhiALeadingAsymptotic_duPhiAAsymptotic_of_centerData`)
-/

namespace CriticalCollapse.Faest305

open Set

/-- Upper bound on `(∂_v r)_a` (arXiv v1 L.1463–1465, L.1470):
for `0 < c²` and `Λ < 0`, `dvRA c Λ p ≤ 1 / 2 + |Λ| * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2))`. -/
lemma dvRA_le_half_add {c Λ : ℝ} (hc0 : 0 < c ^ 2) (p : ℝ × ℝ) :
    dvRA c Λ p ≤ 1 / 2 + |Λ| * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2)) := by
  unfold dvRA
  have h1 : (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    linarith
  have h2 : |Λ| / (c ^ 2 + 2) ≤ |Λ| := by
    apply div_le_self (abs_nonneg Λ)
    linarith
  have h3 : 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) ≤ |Λ| := by
    have h4 : (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) ≤ 1 * |Λ| :=
      mul_le_mul h1 h2 (by positivity) (by norm_num)
    linarith [abs_nonneg Λ]
  have hpow_nonneg : 0 ≤ |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2) := by positivity
  have hmul : 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) *
      |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2) ≤
      |Λ| * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2)) := by
    calc 1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2)) *
          |p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2)
        = (1 / 2 * (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) * (|Λ| / (c ^ 2 + 2))) *
            (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2)) := by ring
      _ ≤ |Λ| * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2)) :=
          mul_le_mul_of_nonneg_right h3 hpow_nonneg
  linarith

/-- Region II comparison `|u|^{-2} ≤ √K * |u|^{1/2 - α} * |v|^{-1/2}` for `3/4 ≤ c² < 1` and
`|u| ≤ 1` (arXiv v1 L.1530–1531). -/
lemma abs_u_inv_sq_le_regionII {c Λ uIn : ℝ} (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1)
    (hΛ : Λ < 0) {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) (habs1 : |p.1| ≤ 1) :
    |p.1| ^ (-2 : ℝ) ≤
      Real.sqrt (Riid288.curveK c Λ) * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) := by
  have hc0 : 0 < c ^ 2 := by linarith
  have hu_pos : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hv_pos : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  set K := Riid288.curveK c Λ
  have hK : 0 < K := Riid288.curveK_pos c hΛ
  have hv_le : |p.2| ≤ K * |p.1| ^ (c ^ 2 + 2) := by
    have hv_lo := hp.2.2.1
    have h1 : 1 + alphaC c / c ^ 2 = c ^ 2 + 2 := Riid288.one_add_alphaC_div_sq hc0
    have hKeq : (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) = K := rfl
    rw [h1, hKeq] at hv_lo
    rw [abs_of_neg hp.2.2.2]
    linarith
  have hv_inv_half : (K * |p.1| ^ (c ^ 2 + 2)) ^ (-(1 / 2 : ℝ)) ≤ |p.2| ^ (-(1 / 2 : ℝ)) := by
    have hle : |p.2| ^ (1 / 2 : ℝ) ≤ (K * |p.1| ^ (c ^ 2 + 2)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hv_pos.le hv_le (by norm_num)
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hv_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hv_pos _) hle
  have hexp_ge : -(1 / 2 : ℝ) - alphaC c - c ^ 2 / 2 ≤ -2 := by
    unfold alphaC
    nlinarith
  have hpow_le : |p.1| ^ (-2 : ℝ) ≤ |p.1| ^ (-(1 / 2 : ℝ) - alphaC c - c ^ 2 / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hu_pos habs1 hexp_ge
  have hsplit : (K * |p.1| ^ (c ^ 2 + 2)) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt K)⁻¹ * |p.1| ^ (-(c ^ 2 / 2) - 1) := by
    rw [Real.mul_rpow hK.le (by positivity), Real.rpow_neg hK.le, ← Real.sqrt_eq_rpow,
      ← Real.rpow_mul hu_pos.le]
    congr 2
    ring
  have hpow_u : |p.1| ^ (-(1 / 2 : ℝ) - alphaC c - c ^ 2 / 2) =
      |p.1| ^ (1 / 2 - alphaC c) * |p.1| ^ (-(c ^ 2 / 2) - 1) := by
    rw [← Real.rpow_add hu_pos]
    congr 1
    ring
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  calc |p.1| ^ (-2 : ℝ)
      ≤ |p.1| ^ (-(1 / 2 : ℝ) - alphaC c - c ^ 2 / 2) := hpow_le
    _ = |p.1| ^ (1 / 2 - alphaC c) * |p.1| ^ (-(c ^ 2 / 2) - 1) := hpow_u
    _ = Real.sqrt K * (|p.1| ^ (1 / 2 - alphaC c) *
          ((Real.sqrt K)⁻¹ * |p.1| ^ (-(c ^ 2 / 2) - 1))) := by
        field_simp [hsqrtK_pos.ne']
    _ = Real.sqrt K * (|p.1| ^ (1 / 2 - alphaC c) * (K * |p.1| ^ (c ^ 2 + 2)) ^ (-(1 / 2 : ℝ))) := by
        rw [hsplit]
    _ ≤ Real.sqrt K * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) := by
        gcongr

/-- Coordinate conversion `(u, v) ↔ (u, V)` for `V = coordV n v = -|v|^{1/(2n)}`
(arXiv v1 L.1512, L.1470):
`|V|^{-n} = |v|^{-1/2}` and `|V|^{-2n + 1} = |v|^{-c²}` when `c² = (2n - 1)/(2n)`. -/
lemma coordV_powers_eq {n : ℕ} (hn : 1 ≤ n) {c v : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    |coordV n v| ^ (-(n : ℝ)) = |v| ^ (-(1 / 2 : ℝ)) ∧
    |coordV n v| ^ (-2 * (n : ℝ) + 1) = |v| ^ (-(c ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hv_nonneg : 0 ≤ |v| := abs_nonneg v
  have hV : |coordV n v| = |v| ^ (1 / (2 * (n : ℝ))) := by
    unfold coordV
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hv_nonneg _)]
  rw [hV, ← Real.rpow_mul hv_nonneg, ← Real.rpow_mul hv_nonneg]
  refine ⟨?_, ?_⟩
  · congr 1
    field_simp
  · congr 1
    rw [hcn]
    field_simp
    ring

/-- Graph node `P:dv-phi-a-leading-asymptotic#Fa-estimate` (arXiv v1 L.1510–1513, L.1469–1472):
pointwise deduction of all three `F_a` error bounds at `p ∈ ℛ^II` from the `#Fa-cancellation`,
`#dv-phi-a-asymptotic`, and `#du-phi-a-asymptotic` bounds at `p`. -/
lemma dvPhiALeadingAsymptotic_faEstimate_of_inputs
    {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ} (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {R : Set (ℝ × ℝ)} {φa : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∈ regionII c Λ uIn) (habs1 : |p.1| ≤ 1)
    {C_fc C_dv C_du : ℝ} (hC_fc : 0 ≤ C_fc) (hC_dv : 0 ≤ C_dv) (hC_du : 0 ≤ C_du)
    (hfc : |2 * partialU R (partialV R φa) p +
        (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| ≤
      C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|))
    (hdv : ∃ e₃ : ℝ, |e₃| ≤ C_dv * |p.1| ^ (2 - alphaC c) ∧
      partialV R φa p = c / Real.sqrt (p.1 * p.2) * (1 + e₃))
    (hdu : ∃ e : ℝ, |e| ≤ C_du * |p.1| ^ (2 - alphaC c) ∧
      partialU R φa p = c / |p.1| * (1 + e)) :
    let Fa_p := 2 * partialU R (partialV R φa) p +
      (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p +
      (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R φa p
    let C₁ := max C_fc 2
    let C₂ := max (C_fc * (1 + C_dv) + (1 + C_du) * Real.sqrt (Riid288.curveK c Λ))
      (2 * (1 + C_du) * |Λ|)
    |Fa_p| ≤ C₁ * (|p.1| ^ (1 - alphaC c) * |partialV R φa p| +
        |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) ∧
    |Fa_p| ≤ C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
        |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) ∧
    |Fa_p| ≤ C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |coordV n p.2| ^ (-(n : ℝ)) +
        |p.1| ^ (c ^ 2) * |coordV n p.2| ^ (-2 * (n : ℝ) + 1)) := by
  intro Fa_p C₁ C₂
  have hc0 : 0 < c ^ 2 := by linarith
  have hu_pos : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hv_pos : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hdvR_pos : 0 < dvRA c Λ p := Phias301.dvRA_pos
  have hr_inv : |(-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R φa p| =
      2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by
    have h1 : (-p.1 / 2)⁻¹ = 2 * |p.1| ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, abs_of_neg hp.2.1]
      field_simp [hp.2.1.ne]
    rw [h1, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hdvR_pos]
    ring
  have hbd1_base : |Fa_p| ≤ C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
      2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by
    dsimp [Fa_p]
    calc |2 * partialU R (partialV R φa) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p +
            (-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R φa p|
        ≤ |2 * partialU R (partialV R φa) p + (-p.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa p| +
            |(-p.1 / 2)⁻¹ * dvRA c Λ p * partialU R φa p| := abs_add_le _ _
      _ ≤ C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
            2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by
          rw [hr_inv]
          exact add_le_add hfc le_rfl
  have hbd1 : |Fa_p| ≤ C₁ * (|p.1| ^ (1 - alphaC c) * |partialV R φa p| +
      |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by
    have ht1 : 0 ≤ |p.1| ^ (1 - alphaC c) * |partialV R φa p| := by positivity
    have ht2 : 0 ≤ |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p| := by positivity
    calc |Fa_p|
        ≤ C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
            2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := hbd1_base
      _ ≤ C₁ * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
            C₁ * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ht1)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ht2)
      _ = C₁ * (|p.1| ^ (1 - alphaC c) * |partialV R φa p| +
            |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := by ring
  have hβ : 0 < 2 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (sub_pos.mpr hc2) (show 0 < c ^ 2 + 2 by positivity)]
  have hw1 : |p.1| ^ (2 - alphaC c) ≤ 1 := Real.rpow_le_one (abs_nonneg _) habs1 hβ.le
  have hc_abs : |c| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hc2.le).trans_eq Real.sqrt_one
  obtain ⟨e₃, he₃, hdv_eq⟩ := hdv
  have h1e₃ : |1 + e₃| ≤ 1 + C_dv := by
    have he₃' : |e₃| ≤ C_dv := he₃.trans (mul_le_of_le_one_right hC_dv hw1)
    calc |1 + e₃| ≤ |1| + |e₃| := abs_add_le 1 e₃
      _ ≤ 1 + C_dv := by norm_num; exact he₃'
  have hprod : p.1 * p.2 = |p.1| * |p.2| := by
    rw [abs_of_neg hp.2.1, abs_of_neg hp.2.2.2]; ring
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
          mul_le_mul hfrac h1e₃ (abs_nonneg _) (by positivity)
      _ = (1 + C_dv) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))) := by ring
  have hterm1 : C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) ≤
      C_fc * (1 + C_dv) * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) := by
    have hpow_u : |p.1| ^ (1 - alphaC c) * |p.1| ^ (-(1 / 2 : ℝ)) = |p.1| ^ (1 / 2 - alphaC c) := by
      rw [← Real.rpow_add hu_pos]
      congr 1
      ring
    calc C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|)
        ≤ C_fc * (|p.1| ^ (1 - alphaC c) *
            ((1 + C_dv) * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))))) := by gcongr
      _ = C_fc * (1 + C_dv) *
            ((|p.1| ^ (1 - alphaC c) * |p.1| ^ (-(1 / 2 : ℝ))) * |p.2| ^ (-(1 / 2 : ℝ))) := by ring
      _ = C_fc * (1 + C_dv) * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) := by
          rw [hpow_u]
  obtain ⟨e, he, hdu_eq⟩ := hdu
  have h1e : |1 + e| ≤ 1 + C_du := by
    have he' : |e| ≤ C_du := he.trans (mul_le_of_le_one_right hC_du hw1)
    calc |1 + e| ≤ |1| + |e| := abs_add_le 1 e
      _ ≤ 1 + C_du := by norm_num; exact he'
  have hdu_bd : |partialU R φa p| ≤ (1 + C_du) * |p.1| ^ (-1 : ℝ) := by
    rw [hdu_eq, abs_mul, abs_div, abs_abs, Real.rpow_neg_one]
    calc |c| / |p.1| * |1 + e|
        ≤ 1 / |p.1| * (1 + C_du) := by gcongr
      _ = (1 + C_du) * |p.1|⁻¹ := by ring
  have hterm2 : 2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) ≤
      (1 + C_du) * Real.sqrt (Riid288.curveK c Λ) *
          (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) +
        2 * (1 + C_du) * |Λ| * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by
    have hu_m2 : |p.1| ^ (-1 : ℝ) * |p.1| ^ (-1 : ℝ) = |p.1| ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hu_pos]
      congr 1
      norm_num
    have hu_c2 : |p.1| ^ (-2 : ℝ) * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2)) =
        |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) := by
      have hadd : |p.1| ^ (-2 : ℝ) * |p.1| ^ (c ^ 2 + 2) = |p.1| ^ (c ^ 2) := by
        rw [← Real.rpow_add hu_pos]
        congr 1
        ring
      calc |p.1| ^ (-2 : ℝ) * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2))
          = (|p.1| ^ (-2 : ℝ) * |p.1| ^ (c ^ 2 + 2)) * |p.2| ^ (-c ^ 2) := by ring
        _ = |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) := by rw [hadd]
    have hdvr_bd := dvRA_le_half_add (Λ := Λ) hc0 p
    have hu_cmp := abs_u_inv_sq_le_regionII hc1 hc2 hΛ hp habs1
    calc 2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|)
        ≤ 2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * ((1 + C_du) * |p.1| ^ (-1 : ℝ))) := by gcongr
      _ = 2 * (1 + C_du) * (|p.1| ^ (-2 : ℝ) * dvRA c Λ p) := by
          rw [← hu_m2]; ring
      _ ≤ 2 * (1 + C_du) *
            (|p.1| ^ (-2 : ℝ) * (1 / 2 + |Λ| * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2)))) := by
          gcongr
      _ = (1 + C_du) * |p.1| ^ (-2 : ℝ) +
            2 * (1 + C_du) * |Λ| * (|p.1| ^ (-2 : ℝ) * (|p.2| ^ (-c ^ 2) * |p.1| ^ (c ^ 2 + 2))) := by
          ring
      _ = (1 + C_du) * |p.1| ^ (-2 : ℝ) +
            2 * (1 + C_du) * |Λ| * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by rw [hu_c2]
      _ ≤ (1 + C_du) * (Real.sqrt (Riid288.curveK c Λ) *
            (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)))) +
            2 * (1 + C_du) * |Λ| * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by gcongr
      _ = (1 + C_du) * Real.sqrt (Riid288.curveK c Λ) *
            (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) +
            2 * (1 + C_du) * |Λ| * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by ring
  have hbd2 : |Fa_p| ≤ C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
      |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by
    have hA_nonneg : 0 ≤ |p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) := by positivity
    have hB_nonneg : 0 ≤ |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) := by positivity
    calc |Fa_p|
        ≤ C_fc * (|p.1| ^ (1 - alphaC c) * |partialV R φa p|) +
            2 * (|p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) := hbd1_base
      _ ≤ (C_fc * (1 + C_dv) + (1 + C_du) * Real.sqrt (Riid288.curveK c Λ)) *
              (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) +
            (2 * (1 + C_du) * |Λ|) * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by
          linarith [hterm1, hterm2]
      _ ≤ C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ))) +
            C₂ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hA_nonneg)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hB_nonneg)
      _ = C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
            |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) := by ring
  obtain ⟨hV1, hV2⟩ := coordV_powers_eq (by omega : 1 ≤ n) hcn
  have hbd3 : |Fa_p| ≤ C₂ * (|p.1| ^ (1 / 2 - alphaC c) * |coordV n p.2| ^ (-(n : ℝ)) +
      |p.1| ^ (c ^ 2) * |coordV n p.2| ^ (-2 * (n : ℝ) + 1)) := by
    rw [hV1, hV2]
    exact hbd2
  exact ⟨hbd1, hbd2, hbd3⟩

/-- Graph node `P:dv-phi-a-leading-asymptotic#Fa-estimate`
(arXiv v1 L.1510–1513, L.1469–1472; `HasCurveCData` consumer shape):
for `n ≥ 4`, `Λ < 0`, and curve-data constant `A > 0`, there exist `U, C > 0`
(depending only on `n, |Λ|, A`) such that for either sign of `c` with `c² = (2n-1)/(2n)`,
any `u_in ∈ [-U, 0)`, and any Region I `C²` solution `(Ω², r, φ)` satisfying `HasCurveCData`
with constant `A`, the approximate-scalar error `F_a` on `ℛ^II = regionII c Λ uIn` satisfies
1. `|F_a(p)| ≤ C (|u|^{1-α} |∂_v φ_a(p)| + |u|⁻¹ (∂_v r)_a(p) |∂_u φ_a(p)|)`,
2. `|F_a(p)| ≤ C (|u|^{1/2-α} |v|^{-1/2} + |u|^{c²} |v|^{-c²})`,
3. `|F_a(p)| ≤ C (|u|^{1/2-α} |V|^{-n} + |u|^{c²} |V|^{-2n+1})`. -/
theorem dvPhiALeadingAsymptotic_faEstimate
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let Fa : ℝ × ℝ → ℝ := fun q =>
          2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
            (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
        IsDoubleNullSolution 2 Λ RI Ω2 r φ →
        HasCurveCData c Λ uIn RI A Ω2 r φ →
        ∀ p ∈ R,
          |Fa p| ≤ C * (|p.1| ^ (1 - alphaC c) * |partialV R φa p| +
              |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) ∧
          |Fa p| ≤ C * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
              |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) ∧
          |Fa p| ≤ C * (|p.1| ^ (1 / 2 - alphaC c) * |coordV n p.2| ^ (-(n : ℝ)) +
              |p.1| ^ (c ^ 2) * |coordV n p.2| ^ (-2 * (n : ℝ) + 1)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := div_pos (by linarith only [hnR]) (by positivity)
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith only [hnR]
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith only [hnR])
  let c₀ := Real.sqrt q
  have hc₀ : 0 < c₀ := Real.sqrt_pos.2 hq0
  have hcn₀ : c₀ ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := Real.sq_sqrt hq0.le
  have hcnNeg : (-c₀) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by
    simpa only [neg_sq] using hcn₀
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨U_fc, hU_fc, C_fc, hC_fc, H_fc⟩ :=
    Phias301.dvPhiALeadingAsymptotic_faCancellation_of_traces n hn Λ hΛ
  obtain ⟨UP, hUP, CP, hCP, HP⟩ :=
    Phia285.dvPhiAAsymptotic_of_sourceTraces n hn Λ hΛ c₀ hc₀.ne' hcn₀ A hA
  obtain ⟨UN, hUN, CN, hCN, HN⟩ :=
    Phia285.dvPhiAAsymptotic_of_sourceTraces n hn Λ hΛ (-c₀) (neg_ne_zero.mpr hc₀.ne') hcnNeg A hA
  obtain ⟨U_du, hU_du, C_du, hC_du, H_du⟩ :=
    Duphia302.dvPhiALeadingAsymptotic_duPhiAAsymptotic n hn Λ hΛ A hA
  obtain ⟨U_ci, hU_ci, H_ci⟩ :=
    Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  let C_dv := max CP CN
  have hC_dv : 0 < C_dv := hCP.trans_le (le_max_left _ _)
  let C₁ := max C_fc 2
  let C₂ := max (C_fc * (1 + C_dv) + (1 + C_du) * Real.sqrt K) (2 * (1 + C_du) * |Λ|)
  let C := max C₁ C₂
  have hC₂_pos : 0 < C₂ := by
    have : 0 < 2 * (1 + C_du) * |Λ| := by positivity
    exact this.trans_le (le_max_right _ _)
  have hC : 0 < C := hC₂_pos.trans_le (le_max_right _ _)
  let U := min 1 (min U_fc (min (min UP UN) (min U_du U_ci)))
  have hU : 0 < U :=
    lt_min one_pos (lt_min hU_fc (lt_min (lt_min hUP hUN) (lt_min hU_du hU_ci)))
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hcn uIn huIn Ω2 r φ RI R θC φC φa Fa hsol hdata p hp
  have hc1 : 3 / 4 ≤ c ^ 2 := by rw [hcn]; exact hqlo
  have hc2 : c ^ 2 < 1 := by rw [hcn]; exact hq1
  have hc_ne : c ≠ 0 := by intro hz; rw [hz] at hc1; norm_num at hc1
  have hK_eq : Riid288.curveK c Λ = K := by
    simp only [Riid288.curveK, zC, hcn]; rfl
  have habs1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith [hp.1, huIn.1, min_le_left 1 (min U_fc (min (min UP UN) (min U_du U_ci)))]
  have hu_fc : uIn ∈ Ico (-U_fc) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_fc (min (min UP UN) (min U_du U_ci))),
      min_le_left U_fc (min (min UP UN) (min U_du U_ci))], huIn.2⟩
  have hu_du : uIn ∈ Ico (-U_du) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_fc (min (min UP UN) (min U_du U_ci))),
      min_le_right U_fc (min (min UP UN) (min U_du U_ci)),
      min_le_right (min UP UN) (min U_du U_ci),
      min_le_left U_du U_ci], huIn.2⟩
  have hu_ci : uIn ∈ Ico (-U_ci) 0 :=
    ⟨by linarith [huIn.1, min_le_right 1 (min U_fc (min (min UP UN) (min U_du U_ci))),
      min_le_right U_fc (min (min UP UN) (min U_du U_ci)),
      min_le_right (min UP UN) (min U_du U_ci),
      min_le_right U_du U_ci], huIn.2⟩
  have hcurve := H_ci c hcn uIn hu_ci Ω2 r φ hdata
  obtain ⟨hθ, hφ⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hc_ne hΛ huIn.2 Ω2 r φ hsol hcurve
  have hfc := (H_fc c hcn uIn hu_fc θC φC hθ hφ p hp).2.2
  have hdu := (H_du c hcn uIn hu_du Ω2 r φ hsol hdata p hp).2
  have htraces : ∀ pt ∈ curveC c Λ uIn,
      θC pt.2 = Real.sqrt (r (uCurve c Λ pt.2, pt.2)) *
        partialV RI φ (uCurve c Λ pt.2, pt.2) / partialV RI r (uCurve c Λ pt.2, pt.2) ∧
      |partialV RI φ (uCurve c Λ pt.2, pt.2) - c / (|pt.2| + Real.sqrt (pt.1 * pt.2))| ≤
        A * |pt.1| ^ (1 - alphaC c) ∧
      |r (uCurve c Λ pt.2, pt.2) - (pt.2 - pt.1) / 2| ≤ A * |pt.1| ^ 3 ∧
      |partialV RI r (uCurve c Λ pt.2, pt.2) - 1 / 2| ≤ A * |pt.1| ^ (2 - alphaC c) := by
    intro pt hpt
    have hmem := (Riid288.mem_curveC_iff_uCurve (sq_pos_of_ne_zero hc_ne) hΛ huIn.2).1 hpt
    have hpt_eq : (uCurve c Λ pt.2, pt.2) = pt := Prod.ext hmem.2.symm rfl
    obtain ⟨_, _, hf, _, hr, _, hvr, _⟩ := hdata pt hpt
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> rwa [hpt_eq]
  have hdv : ∃ e₃ : ℝ, |e₃| ≤ C_dv * |p.1| ^ (2 - alphaC c) ∧
      partialV R φa p = c / Real.sqrt (p.1 * p.2) * (1 + e₃) := by
    have hsign : c = c₀ ∨ c = -c₀ := by
      rcases le_or_gt 0 c with hc | hc
      · left; nlinarith only [hcn, hcn₀, hc, hc₀]
      · right; nlinarith only [hcn, hcn₀, hc, hc₀]
    rcases hsign with rfl | rfl
    · have huP : uIn ∈ Ico (-UP) 0 :=
        ⟨by linarith [huIn.1, min_le_right 1 (min U_fc (min (min UP UN) (min U_du U_ci))),
          min_le_right U_fc (min (min UP UN) (min U_du U_ci)),
          min_le_left (min UP UN) (min U_du U_ci),
          min_le_left UP UN], huIn.2⟩
      obtain ⟨_, _, e₃, _, _, he₃, _, _, hl, _⟩ :=
        HP uIn huP θC φC hθ hφ
          (fun v => r (uCurve c₀ Λ v, v))
          (fun v => partialV RI r (uCurve c₀ Λ v, v))
          (fun v => partialV RI φ (uCurve c₀ Λ v, v))
          htraces p hp
      exact ⟨e₃, he₃.trans (mul_le_mul_of_nonneg_right (le_max_left CP CN) (by positivity)), hl⟩
    · have huN : uIn ∈ Ico (-UN) 0 :=
        ⟨by linarith [huIn.1, min_le_right 1 (min U_fc (min (min UP UN) (min U_du U_ci))),
          min_le_right U_fc (min (min UP UN) (min U_du U_ci)),
          min_le_left (min UP UN) (min U_du U_ci),
          min_le_right UP UN], huIn.2⟩
      obtain ⟨_, _, e₃, _, _, he₃, _, _, hl, _⟩ :=
        HN uIn huN θC φC hθ hφ
          (fun v => r (uCurve (-c₀) Λ v, v))
          (fun v => partialV RI r (uCurve (-c₀) Λ v, v))
          (fun v => partialV RI φ (uCurve (-c₀) Λ v, v))
          htraces p hp
      exact ⟨e₃, he₃.trans (mul_le_mul_of_nonneg_right (le_max_right CP CN) (by positivity)), hl⟩
  obtain ⟨hb1, hb2, hb3⟩ :=
    dvPhiALeadingAsymptotic_faEstimate_of_inputs hn hc1 hc2 hcn hΛ hp habs1
      hC_fc.le hC_dv.le hC_du.le hfc hdv hdu
  rw [hK_eq] at hb2 hb3
  have hdvR_nonneg : 0 ≤ dvRA c Λ p := Phias301.dvRA_pos.le
  refine ⟨?_, ?_, ?_⟩
  · exact hb1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  · exact hb2.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))
  · exact hb3.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))

/-- Graph node `P:dv-phi-a-leading-asymptotic#Fa-estimate`
(arXiv v1 L.1510–1513, L.1469–1472; `C(n, |Λ|)` scope):
instantiating the landed `#dv-phi-a-asymptotic` export
(`Phia285.dvPhiALeadingAsymptotic_dvPhiAAsymptotic_sourceTraces`), `#Fa-cancellation`
(`Phias301.dvPhiALeadingAsymptotic_faCancellation_of_traces`), and `#du-phi-a-asymptotic`
(`Duphia302.dvPhiALeadingAsymptotic_duPhiAAsymptotic_of_centerData`) for any Region I `C²`
solution with `HasCenterData`. Both `U` and `C` depend only on `n` and `|Λ|`. -/
theorem dvPhiALeadingAsymptotic_faEstimate_of_centerData
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        let RI := regionI c Λ uIn
        let R := regionII c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let Fa : ℝ × ℝ → ℝ := fun q =>
          2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
            (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
        IsDoubleNullSolution 2 Λ RI Ω2 r φ →
        HasCenterData RI (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R,
          |Fa p| ≤ C * (|p.1| ^ (1 - alphaC c) * |partialV R φa p| +
              |p.1| ^ (-1 : ℝ) * dvRA c Λ p * |partialU R φa p|) ∧
          |Fa p| ≤ C * (|p.1| ^ (1 / 2 - alphaC c) * |p.2| ^ (-(1 / 2 : ℝ)) +
              |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) ∧
          |Fa p| ≤ C * (|p.1| ^ (1 / 2 - alphaC c) * |coordV n p.2| ^ (-(n : ℝ)) +
              |p.1| ^ (c ^ 2) * |coordV n p.2| ^ (-2 * (n : ℝ) + 1)) := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := div_pos (by linarith only [hnR]) (by positivity)
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith only [hnR]
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith only [hnR])
  let c₀ := Real.sqrt q
  have hcn₀ : c₀ ^ 2 = q := Real.sq_sqrt hq0.le
  have hcnNeg : (-c₀) ^ 2 = q := by simpa only [neg_sq] using hcn₀
  let AP := Phia285.sourceCurveDataConstant Λ hΛ c₀ (by rwa [hcn₀]) (by rwa [hcn₀])
  let AN := Phia285.sourceCurveDataConstant Λ hΛ (-c₀) (by rwa [hcnNeg]) (by rwa [hcnNeg])
  have hAP : 0 < AP := Phia285.sourceCurveDataConstant_pos Λ hΛ c₀ (by rwa [hcn₀]) (by rwa [hcn₀])
  have hAN : 0 < AN := Phia285.sourceCurveDataConstant_pos Λ hΛ (-c₀) (by rwa [hcnNeg]) (by rwa [hcnNeg])
  obtain ⟨UP, hUP, HP⟩ := Phia285.sourceCurveDataConstant_bounds Λ hΛ c₀ (by rwa [hcn₀]) (by rwa [hcn₀])
  obtain ⟨UN, hUN, HN⟩ := Phia285.sourceCurveDataConstant_bounds Λ hΛ (-c₀) (by rwa [hcnNeg]) (by rwa [hcnNeg])
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨U_fc, hU_fc, C_fc, hC_fc, H_fc⟩ :=
    Phias301.dvPhiALeadingAsymptotic_faCancellation_of_traces n hn Λ hΛ
  obtain ⟨U_dv, hU_dv, C_dv, hC_dv, H_dv⟩ :=
    Phia285.dvPhiALeadingAsymptotic_dvPhiAAsymptotic_sourceTraces n hn Λ hΛ
  obtain ⟨U_du, hU_du, C_du, hC_du, H_du⟩ :=
    Duphia302.dvPhiALeadingAsymptotic_duPhiAAsymptotic_of_centerData n hn Λ hΛ
  obtain ⟨U_ciP, hU_ciP, H_ciP⟩ :=
    Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ AP hAP
  obtain ⟨U_ciN, hU_ciN, H_ciN⟩ :=
    Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ AN hAN
  let C₁ := max C_fc 2
  let C₂ := max (C_fc * (1 + C_dv) + (1 + C_du) * Real.sqrt K) (2 * (1 + C_du) * |Λ|)
  let C := max C₁ C₂
  have hC₂_pos : 0 < C₂ := by
    have : 0 < 2 * (1 + C_du) * |Λ| := by positivity
    exact this.trans_le (le_max_right _ _)
  have hC : 0 < C := hC₂_pos.trans_le (le_max_right _ _)
  let U := min 1 (min (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN)))
  have hU : 0 < U :=
    lt_min one_pos (lt_min (lt_min hU_fc (lt_min hU_dv hU_du)) (lt_min (lt_min hUP hUN) (lt_min hU_ciP hU_ciN)))
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hcn uIn huIn Ω2 r φ RI R θC φC φa Fa hsol hctr p hp
  have hc1 : 3 / 4 ≤ c ^ 2 := by rw [hcn]; exact hqlo
  have hc2 : c ^ 2 < 1 := by rw [hcn]; exact hq1
  have hc_ne : c ≠ 0 := by intro hz; rw [hz] at hc1; norm_num at hc1
  have hK_eq : Riid288.curveK c Λ = K := by
    simp only [Riid288.curveK, zC, hcn]; rfl
  have habs1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    linarith [hp.1, huIn.1,
      min_le_left 1 (min (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN)))]
  have hu_fc : uIn ∈ Ico (-U_fc) 0 :=
    ⟨by linarith [huIn.1,
      min_le_right 1 (min (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN))),
      min_le_left (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN)),
      min_le_left U_fc (min U_dv U_du)], huIn.2⟩
  have hu_dv : uIn ∈ Ico (-U_dv) 0 :=
    ⟨by linarith [huIn.1,
      min_le_right 1 (min (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN))),
      min_le_left (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN)),
      min_le_right U_fc (min U_dv U_du),
      min_le_left U_dv U_du], huIn.2⟩
  have hu_du : uIn ∈ Ico (-U_du) 0 :=
    ⟨by linarith [huIn.1,
      min_le_right 1 (min (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN))),
      min_le_left (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN)),
      min_le_right U_fc (min U_dv U_du),
      min_le_right U_dv U_du], huIn.2⟩
  have hsign : c = c₀ ∨ c = -c₀ := by
    rcases le_or_gt 0 c with hc | hc
    · left; nlinarith only [hcn, hcn₀, hc, Real.sqrt_nonneg q]
    · right; nlinarith only [hcn, hcn₀, hc, Real.sqrt_nonneg q]
  have hdu := (H_du c hcn uIn hu_du Ω2 r φ hsol hctr p hp).2
  have htrace_dv :
      ContDiffOn ℝ 1 θC (Ico (vCurve c Λ uIn) 0) ∧
      ContDiffOn ℝ 1 φC (Ico uIn 0) ∧
      ∃ e₃ : ℝ, |e₃| ≤ C_dv * |p.1| ^ (2 - alphaC c) ∧
        partialV R φa p = c / Real.sqrt (p.1 * p.2) * (1 + e₃) := by
    rcases hsign with rfl | rfl
    · have huP : uIn ∈ Ico (-UP) 0 :=
        ⟨by linarith [huIn.1,
          min_le_right 1 (min (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN))),
          min_le_right (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN)),
          min_le_left (min UP UN) (min U_ciP U_ciN),
          min_le_left UP UN], huIn.2⟩
      have hu_ciP : uIn ∈ Ico (-U_ciP) 0 :=
        ⟨by linarith [huIn.1,
          min_le_right 1 (min (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN))),
          min_le_right (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN)),
          min_le_right (min UP UN) (min U_ciP U_ciN),
          min_le_left U_ciP U_ciN], huIn.2⟩
      have hdata := HP uIn huP Ω2 r φ hsol hctr
      have hcurve := H_ciP c₀ hcn uIn hu_ciP Ω2 r φ hdata
      obtain ⟨hθ, hφ⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hc_ne hΛ huIn.2 Ω2 r φ hsol hcurve
      have htraces := Phia285.sourceTraces_of_curveData hc_ne hΛ huIn.2 Ω2 r φ θC hdata
        (fun _ _ => rfl)
      obtain ⟨_, _, e₃, _, _, he₃, _, _, hl, _⟩ :=
        H_dv c₀ hcn uIn hu_dv θC φC hθ hφ
          (fun v => r (uCurve c₀ Λ v, v))
          (fun v => partialV RI r (uCurve c₀ Λ v, v))
          (fun v => partialV RI φ (uCurve c₀ Λ v, v))
          htraces p hp
      exact ⟨hθ, hφ, e₃, he₃, hl⟩
    · have huN : uIn ∈ Ico (-UN) 0 :=
        ⟨by linarith [huIn.1,
          min_le_right 1 (min (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN))),
          min_le_right (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN)),
          min_le_left (min UP UN) (min U_ciP U_ciN),
          min_le_right UP UN], huIn.2⟩
      have hu_ciN : uIn ∈ Ico (-U_ciN) 0 :=
        ⟨by linarith [huIn.1,
          min_le_right 1 (min (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN))),
          min_le_right (min U_fc (min U_dv U_du)) (min (min UP UN) (min U_ciP U_ciN)),
          min_le_right (min UP UN) (min U_ciP U_ciN),
          min_le_right U_ciP U_ciN], huIn.2⟩
      have hdata := HN uIn huN Ω2 r φ hsol hctr
      have hcurve := H_ciN (-c₀) hcn uIn hu_ciN Ω2 r φ hdata
      obtain ⟨hθ, hφ⟩ := Rii283.scalarApproxOnCurveC_trace_regularity hc_ne hΛ huIn.2 Ω2 r φ hsol hcurve
      have htraces := Phia285.sourceTraces_of_curveData hc_ne hΛ huIn.2 Ω2 r φ θC hdata
        (fun _ _ => rfl)
      obtain ⟨_, _, e₃, _, _, he₃, _, _, hl, _⟩ :=
        H_dv (-c₀) hcn uIn hu_dv θC φC hθ hφ
          (fun v => r (uCurve (-c₀) Λ v, v))
          (fun v => partialV RI r (uCurve (-c₀) Λ v, v))
          (fun v => partialV RI φ (uCurve (-c₀) Λ v, v))
          htraces p hp
      exact ⟨hθ, hφ, e₃, he₃, hl⟩
  obtain ⟨hθ, hφ, hdv⟩ := htrace_dv
  have hfc := (H_fc c hcn uIn hu_fc θC φC hθ hφ p hp).2.2
  obtain ⟨hb1, hb2, hb3⟩ :=
    dvPhiALeadingAsymptotic_faEstimate_of_inputs hn hc1 hc2 hcn hΛ hp habs1
      hC_fc.le hC_dv.le hC_du.le hfc hdv hdu
  rw [hK_eq] at hb2 hb3
  have hdvR_nonneg : 0 ≤ dvRA c Λ p := Phias301.dvRA_pos.le
  refine ⟨?_, ?_, ?_⟩
  · exact hb1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity))
  · exact hb2.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))
  · exact hb3.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity))

end CriticalCollapse.Faest305
