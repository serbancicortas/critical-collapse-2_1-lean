module

public import CriticalCollapse.Proofs.BdFam.RectangleCalculus
public import CriticalCollapse.Proofs.BdFam.NphiCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace CriticalCollapse.BdFam.Source

open Set Gt36 MeasureTheory intervalIntegral

/-- Graph nodes BD-NPHI and BD-AT0, S2-C0 transport step
(BDFAM-CLOSE section 2.1(iv)): the wave equation gives the square-root
radius integrating factor, with frozen derivatives on a closed chart. -/
theorem scalar_integrating_factor_REG {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {Lambda u a b : ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hab : a ≤ b)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D ∧ (u, x) ∈ closure (interior D))
    (hr : ∀ x ∈ Icc a b, 0 < r (u, x)) :
    ContinuousOn (fun x => Real.sqrt (r (u, x)) * partialU D phi (u, x)) (Icc a b) ∧
    (∀ x ∈ Ioo a b, HasDerivWithinAt
      (fun y => Real.sqrt (r (u, y)) * partialU D phi (u, y))
      (-(partialU D r (u, x) * partialV D phi (u, x)) / (2 * Real.sqrt (r (u, x))))
      (Ioi x) x) ∧
    IntervalIntegrable
      (fun x => -(partialU D r (u, x) * partialV D phi (u, x)) /
        (2 * Real.sqrt (r (u, x)))) volume a b := by
  have hr1 : ContDiffOn ℝ 1 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hphi2 : ContDiffOn ℝ 2 phi D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hX1 : ContDiffOn ℝ 1 (partialU D phi) D :=
    Calc.contDiffOn_partialU hsol.2.1 hphi2
  have hR := chart_slice_REG hab hsol.2.1 (fun x hx => (hDomain x hx).1) hr1
  have hX := chart_slice_REG hab hsol.2.1 (fun x hx => (hDomain x hx).1) hX1
  have hc : ContinuousOn (fun x : ℝ => (u, x)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hru : ContinuousOn (fun x => partialU D r (u, x)) (Icc a b) :=
    (Calc.contDiffOn_partialU hsol.2.1 hr1).continuousOn.comp hc
      (fun x hx => (hDomain x hx).1)
  have hpv : ContinuousOn (fun x => partialV D phi (u, x)) (Icc a b) :=
    (Calc.contDiffOn_partialV hsol.2.1 hphi2).continuousOn.comp hc
      (fun x hx => (hDomain x hx).1)
  refine ⟨hR.1.sqrt.mul hX.1, ?_, ?_⟩
  · intro x hx
    have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hr0 := hr x hxI
    have hs : Real.sqrt (r (u, x)) ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
    have hd := ((hR.2.1 x hx).sqrt hr0.ne').mul (hX.2.1 x hx)
    have hw := BdBondi.bdBondi_nullPhi_w hsol
      (hDomain x hxI).1 (hDomain x hxI).2 hr0.ne'
    convert hd using 1
    rw [hw]
    field_simp [hs, hr0.ne']
    rw [Real.sq_sqrt hr0.le]
    ring
  · exact ((hru.mul hpv).neg.div (hR.1.sqrt.const_mul 2)
      (fun x hx => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hr x hx)).ne')).intervalIntegrable_of_Icc hab

/-- Graph nodes BD-NPHI and BD-AT0, S2-C0 section 2.1(iv):
comparison of square roots uses only the two-sided radius estimate. -/
theorem scalar_sqrt_comparison {U Cr r : ℝ} (hU : 0 < U) (hCr : 1 ≤ Cr)
    (hr : U / Cr ≤ r ∧ r ≤ Cr * U) :
    Real.sqrt U / Cr ≤ Real.sqrt r ∧ Real.sqrt r ≤ Cr * Real.sqrt U := by
  have hCr0 : 0 < Cr := by linarith
  have hr0 : 0 < r := (div_pos hU hCr0).trans_le hr.1
  have hCr2 : Cr ≤ Cr ^ 2 := by nlinarith
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt hU.le]
    apply (div_le_iff₀ (sq_pos_of_pos hCr0)).2
    have h1 := (div_le_iff₀ hCr0).mp hr.1
    have h2 := mul_le_mul_of_nonneg_right hCr2 hr0.le
    nlinarith
  · apply (Real.sqrt_le_left (mul_nonneg hCr0.le (Real.sqrt_nonneg U))).2
    rw [mul_pow, Real.sq_sqrt hU.le]
    have h := mul_le_mul_of_nonneg_right hCr2 hU.le
    linarith [hr.2]

/-- Graph nodes BD-NPHI and BD-AT0, S2-C0 section 2.1(iv):
incoming null-scalar data propagate with a constant independent of the
initial cone and strip endpoint. The n-th width power is retained. -/
theorem scalar_transport_bound {n : ℕ} (hn : 1 ≤ n)
    {D : Set (ℝ × ℝ)} {Omega2 r phi : ℝ × ℝ → ℝ}
    {Lambda u a b c Cr A Cp C1 CW : ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hab : a ≤ b) (hb : b ≤ 0)
    (hDomain : ∀ x ∈ Icc a b, (u, x) ∈ D ∧ (u, x) ∈ closure (interior D))
    (hU : 0 < |u|) (hU1 : |u| ≤ 1) (hc : 0 ≤ c + 1)
    (hCr : 1 ≤ Cr) (hA : 0 ≤ A) (hCp : 0 ≤ Cp) (hC1 : 0 ≤ C1)
    (hwidth : |a| ≤ 1) (hwidthN : |a| ^ n ≤ CW * |u| ^ (1 / 2 : ℝ))
    (hR : ∀ x ∈ Icc a b, |u| / Cr ≤ r (u, x) ∧ r (u, x) ≤ Cr * |u|)
    (hru : ∀ x ∈ Icc a b, |partialU D r (u, x)| ≤ A)
    (hphiV : ∀ x ∈ Icc a b, |partialV D phi (u, x)| ≤ Cp *
      (|u| ^ (c + 1) + |x| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)))
    (hIncoming : |partialU D phi (u, a)| ≤ C1 * |u| ^ (-1 : ℝ)) :
    |partialU D phi (u, b)| ≤
      (Cr ^ 2 * (C1 + A * Cp / 2 * (1 + CW))) * |u| ^ (-1 : ℝ) := by
  have hCr0 : 0 < Cr := by linarith
  have hR0 : ∀ x ∈ Icc a b, 0 < r (u, x) :=
    fun x hx => (div_pos hU hCr0).trans_le (hR x hx).1
  have hREG := scalar_integrating_factor_REG hsol hab hDomain hR0
  let s := Real.sqrt |u|
  have hs : 0 < s := Real.sqrt_pos.mpr hU
  have hs2 : s ^ 2 = |u| := Real.sq_sqrt hU.le
  let M := A * Cp * Cr / (2 * s)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hforce : ∀ x ∈ Icc a b,
      |-(partialU D r (u, x) * partialV D phi (u, x)) /
          (2 * Real.sqrt (r (u, x)))| ≤ M *
        (|u| ^ (c + 1) + |x| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)) := by
    intro x hx
    have hsq := (scalar_sqrt_comparison hU hCr (hR x hx)).1
    change s / Cr ≤ Real.sqrt (r (u, x)) at hsq
    rw [abs_div, abs_neg, abs_mul,
      abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hR0 x hx)))]
    calc
      _ ≤ (A * (Cp * (|u| ^ (c + 1) + |x| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)))) /
          (2 * (s / Cr)) := by gcongr; exact hru x hx; exact hphiV x hx
      _ = _ := by dsimp [M]; field_simp
  have hsup : ∀ x ∈ Icc a b,
      |-(partialU D r (u, x) * partialV D phi (u, x)) /
          (2 * Real.sqrt (r (u, x)))| ≤ M *
        (|u| ^ (c + 1) + |a| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)) := by
    intro x hx
    have hxa : |x| ≤ |a| := by
      rw [abs_of_nonpos (hx.2.trans hb), abs_of_nonpos (hab.trans hb)]
      linarith [hx.1]
    apply (hforce x hx).trans
    gcongr
  have hInt := BdFam.integral_abs_le_length hab hREG.2.2 hsup
  have hlen : b - a ≤ |a| := by rw [abs_of_nonpos (hab.trans hb)]; linarith
  have hInt' := hInt.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have hpow : |a| * |a| ^ (n - 1) = |a| ^ n := by
    rw [← pow_succ']; congr 1; omega
  have hWidthProduct : |a| ^ n * |u| ^ (-1 / 2 : ℝ) ≤ CW := by
    calc
      _ ≤ (CW * |u| ^ (1 / 2 : ℝ)) * |u| ^ (-1 / 2 : ℝ) := by gcongr
      _ = CW := by rw [mul_assoc, ← Real.rpow_add hU]; norm_num
  have hFirst : |a| * |u| ^ (c + 1) ≤ 1 :=
    (mul_le_mul hwidth (Real.rpow_le_one hU.le hU1 hc) (by positivity) (by norm_num)).trans_eq (by ring)
  have hIntBound : (∫ x in a..b,
      |-(partialU D r (u, x) * partialV D phi (u, x)) /
        (2 * Real.sqrt (r (u, x)))|) ≤ M * (1 + CW) := by
    calc
      _ ≤ |a| * (M * (|u| ^ (c + 1) + |a| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ))) := hInt'
      _ = M * (|a| * |u| ^ (c + 1) + (|a| * |a| ^ (n - 1)) * |u| ^ (-1 / 2 : ℝ)) := by ring
      _ = M * (|a| * |u| ^ (c + 1) + |a| ^ n * |u| ^ (-1 / 2 : ℝ)) := by rw [hpow]
      _ ≤ _ := by gcongr
  have hvar := (BdFam.variation_le_integral hab hREG.1 hREG.2.1 hREG.2.2).trans hIntBound
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hstart : |Real.sqrt (r (u, a)) * partialU D phi (u, a)| ≤
      Cr * s * (C1 / |u|) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul ((scalar_sqrt_comparison hU hCr (hR a haI)).2)
    · simpa only [Real.rpow_neg_one, div_eq_mul_inv] using hIncoming
    · exact abs_nonneg _
    · positivity
  have hY : s / Cr * |partialU D phi (u, b)| ≤
      Cr * s * (C1 / |u|) + M * (1 + CW) := by
    calc
      _ ≤ Real.sqrt (r (u, b)) * |partialU D phi (u, b)| := by
        gcongr; exact (scalar_sqrt_comparison hU hCr (hR b hbI)).1
      _ = |Real.sqrt (r (u, b)) * partialU D phi (u, b)| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ |Real.sqrt (r (u, a)) * partialU D phi (u, a)| + M * (1 + CW) := by
        have h := abs_add_le
          (Real.sqrt (r (u, a)) * partialU D phi (u, a))
          (Real.sqrt (r (u, b)) * partialU D phi (u, b) -
            Real.sqrt (r (u, a)) * partialU D phi (u, a))
        simp only [add_sub_cancel] at h
        linarith
      _ ≤ _ := add_le_add hstart le_rfl
  have hmul := mul_le_mul_of_nonneg_left hY (mul_nonneg hCr0.le hs.le)
  have hleft : Cr * s * (s / Cr * |partialU D phi (u, b)|) =
      |u| * |partialU D phi (u, b)| := by
    calc
      _ = s ^ 2 * |partialU D phi (u, b)| := by field_simp
      _ = _ := by rw [hs2]
  have hright : Cr * s * (Cr * s * (C1 / |u|) + M * (1 + CW)) =
      Cr ^ 2 * (C1 + A * Cp / 2 * (1 + CW)) := by
    dsimp [M]
    field_simp
    nlinarith [hs2]
  rw [hleft, hright] at hmul
  rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  exact (le_div_iff₀ hU).2 (by simpa only [mul_comm] using hmul)

end CriticalCollapse.BdFam.Source
