module

public import CriticalCollapse.Proofs.BpChainB.ConeAlgebra
public import CriticalCollapse.Proofs.BpChainB.Region

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-a#cone-inequalities (F7),:
the incoming-cone weighted integral comparison. This proves the integral step,
using the monotonicity and pointwise F1 bounds supplied by BP-BS. -/
theorem bpPertA_cone_F7 {u0 u A : ℝ} {b gamma : ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hc : ContinuousOn gamma (Icc u0 u))
    (hg : ∀ t ∈ Icc u0 u, 0 ≤ gamma t)
    (hb : ∀ t ∈ Icc u0 u, b t ≤ b u)
    (hF1 : ∀ t ∈ Icc u0 u, Real.exp (-b t) * gamma t ≤ 2 * A) :
    Real.exp (-b u / 2) * (∫ t in u0..u, (|t| * gamma t) ^ (3 / 2 : ℝ)) ≤
      Real.sqrt (2 * A) * |u| ^ (-1 / 2 : ℝ) * ∫ t in u0..u, t ^ 2 * gamma t := by
  have hsource : ContinuousOn (fun t => (|t| * gamma t) ^ (3 / 2 : ℝ)) (Icc u0 u) :=
    (continuousOn_id.abs.mul hc).rpow_const (by norm_num)
  have htarget : ContinuousOn (fun t => Real.sqrt (2 * A) * |u| ^ (-1 / 2 : ℝ) *
      (t ^ 2 * gamma t)) (Icc u0 u) := by fun_prop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hu.1
    ((hsource.const_mul _).intervalIntegrable_of_Icc (μ := volume) hu.1)
    (htarget.intervalIntegrable_of_Icc (μ := volume) hu.1)
  intro t ht
  have hgn := hg t ht
  have he : Real.exp (-b u) * gamma t ≤ 2 * A :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hb t ht))) hgn).trans (hF1 t ht)
  have hroot : Real.exp (-b u / 2) * Real.sqrt (gamma t) ≤ Real.sqrt (2 * A) := by
    rw [Real.exp_half, ← Real.sqrt_mul (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt he
  have hid : (|t| * gamma t) ^ (3 / 2 : ℝ) =
      |t| ^ (3 / 2 : ℝ) * gamma t * Real.sqrt (gamma t) := by
    rw [Real.mul_rpow (abs_nonneg t) hgn,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_one_add' hgn (by norm_num), ← Real.sqrt_eq_rpow]
    ring
  rw [hid]
  calc
    _ = (|t| ^ (3 / 2 : ℝ) * gamma t) *
      (Real.exp (-b u / 2) * Real.sqrt (gamma t)) := by ring
    _ ≤ (|t| ^ (3 / 2 : ℝ) * gamma t) * Real.sqrt (2 * A) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ (t ^ 2 * |u| ^ (-1 / 2 : ℝ) * gamma t) * Real.sqrt (2 * A) := by
      gcongr
      exact bpPertA_cone_power ht.2 hu.2
    _ = _ := by ring

/-- BP-PERT-a#cone-inequalities (F8a-b),:
the two weighted x consequences of F1 and the proved F7 estimate. -/
theorem bpPertA_cone_F8ab {u A L gamma b s x : ℝ}
    (hu : u < 0) (hg : 0 ≤ gamma) (hA : 0 ≤ A) (_hL : 0 < L)
    (_hs : 0 ≤ s) (hx : 0 ≤ x)
    (hF1 : Real.exp (-b) * gamma ≤ 2 * A)
    (hF7 : Real.exp (-b / 2) * x ≤ Real.sqrt (2 * A) * |u| ^ (-1 / 2 : ℝ) * (16 / L) * s) :
    (Real.sqrt (|u| * gamma) * Real.exp (-b) * x ≤ (32 * A / L) * s ∧
      |u| * gamma * Real.exp (-b) * x ≤ (32 * A / L) * s * Real.sqrt (|u| * gamma)) ∧
    |u| * gamma * Real.exp (-b) * x ≤
      (16 * Real.sqrt (2 * A) / L) * s * |u| ^ (1 / 2 : ℝ) * gamma * Real.exp (-b / 2) := by
  have hau : 0 < |u| := abs_pos.mpr hu.ne
  have hexp : Real.exp (-b) = Real.exp (-b / 2) * Real.exp (-b / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hroot : Real.exp (-b / 2) * Real.sqrt gamma ≤ Real.sqrt (2 * A) := by
    rw [Real.exp_half, ← Real.sqrt_mul (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt hF1
  have hcancel : |u| ^ (1 / 2 : ℝ) * |u| ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hau]; norm_num
  have hrootu : Real.sqrt |u| = |u| ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hbound : Real.sqrt (|u| * gamma) * Real.exp (-b) * x ≤ (32 * A / L) * s := by
    calc
      _ = |u| ^ (1 / 2 : ℝ) *
          (Real.exp (-b / 2) * Real.sqrt gamma) * (Real.exp (-b / 2) * x) := by
        rw [Real.sqrt_mul (abs_nonneg u), hrootu, hexp]; ring
      _ ≤ |u| ^ (1 / 2 : ℝ) * Real.sqrt (2 * A) *
          (Real.sqrt (2 * A) * |u| ^ (-1 / 2 : ℝ) * (16 / L) * s) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hroot (by positivity)
        · exact hF7
        · positivity
        · positivity
      _ = _ := by
        have hsqrt := Real.sq_sqrt (show 0 ≤ 2 * A by positivity)
        calc
          _ = (|u| ^ (1 / 2 : ℝ) * |u| ^ (-1 / 2 : ℝ)) *
              Real.sqrt (2 * A) ^ 2 * (16 / L) * s := by ring
          _ = _ := by rw [hcancel, hsqrt]; ring
  constructor
  · refine ⟨hbound, ?_⟩
    have hh := mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg (|u| * gamma))
    have hsqrt := Real.sq_sqrt (mul_nonneg (abs_nonneg u) hg)
    calc
      _ = Real.sqrt (|u| * gamma) ^ 2 * Real.exp (-b) * x := by rw [hsqrt]
      _ = (Real.sqrt (|u| * gamma) * Real.exp (-b) * x) * Real.sqrt (|u| * gamma) := by ring
      _ ≤ _ := hh
  · have hh := mul_le_mul_of_nonneg_left hF7
      (show 0 ≤ |u| * gamma * Real.exp (-b / 2) by positivity)
    calc
      _ = (|u| * gamma * Real.exp (-b / 2)) * (Real.exp (-b / 2) * x) := by rw [hexp]; ring
      _ ≤ _ := hh
      _ = _ := by
        have hid : |u| * |u| ^ (-1 / 2 : ℝ) = |u| ^ (1 / 2 : ℝ) := by
          calc
            _ = |u| ^ (1 : ℝ) * |u| ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hau]; norm_num
        calc
          _ = (|u| * |u| ^ (-1 / 2 : ℝ)) * gamma * Real.exp (-b / 2) *
              Real.sqrt (2 * A) * (16 / L) * s := by ring
          _ = _ := by rw [hid]; ring

/-- BP-PERT-a#cone-inequalities (F8c),:
the remaining weighted cubic gamma comparison follows directly from F1. -/
theorem bpPertA_cone_F8c {u U gamma A b : ℝ}
    (hg : 0 ≤ gamma) (hU : |u| ≤ U) (hF1 : Real.exp (-b) * gamma ≤ 2 * A) :
    Real.exp (-b) * (|u| * gamma) ^ (3 / 2 : ℝ) ≤
      U * Real.sqrt (2 * A) * Real.exp (-b / 2) * |u| ^ (1 / 2 : ℝ) * gamma := by
  have hroot : Real.exp (-b / 2) * Real.sqrt gamma ≤ Real.sqrt (2 * A) := by
    rw [Real.exp_half, ← Real.sqrt_mul (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt hF1
  have hstep := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hroot (abs_nonneg u))
    (show 0 ≤ Real.exp (-b / 2) * |u| ^ (1 / 2 : ℝ) * gamma by positivity)
  have hU' := mul_le_mul_of_nonneg_right hU
    (show 0 ≤ Real.sqrt (2 * A) * Real.exp (-b / 2) * |u| ^ (1 / 2 : ℝ) * gamma by positivity)
  have hid : (|u| * gamma) ^ (3 / 2 : ℝ) =
      |u| * |u| ^ (1 / 2 : ℝ) * (gamma * Real.sqrt gamma) := by
    rw [Real.mul_rpow (abs_nonneg u) hg,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_one_add' (abs_nonneg u) (by norm_num),
      Real.rpow_one_add' hg (by norm_num)]
    simp only [← Real.sqrt_eq_rpow]
  have hexp : Real.exp (-b) = Real.exp (-b / 2) * Real.exp (-b / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hid, hexp]
  nlinarith only [hstep, hU']

end CriticalCollapse.BpChainB
