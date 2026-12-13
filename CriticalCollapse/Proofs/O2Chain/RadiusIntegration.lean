module

public import CriticalCollapse.Proofs.O2Chain.Summability
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-RI-L1 (RR-O2 §3.4, radius integration): integrate
the actual I-e outgoing radius difference from the centre. For
`s=c²+4 theta<1`, the power of |u| is exactly three and the coefficient
is independent of the curve endpoint. The centre trace is the common zero
radius trace of the two source solutions. -/
theorem o2RiL1_integratedRadius
    {D : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ} {u v C R ε s : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hre : ContDiffOn ℝ 2 re D)
    (huv : u ≤ v) (hv : v < 0) (hs : s < 1)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hseg : ∀ t ∈ Icc u v, (u, t) ∈ D)
    (hcenter : re (u, u) = r (u, u))
    (hrad : ∀ t ∈ Icc u v, |r (u, t)| ≤ R * |u|)
    (hIe : ∀ t ∈ Icc u v,
      |partialV D (fun q => re q - r q) (u, t)| ≤ C * ε * r (u, t) ^ 2 * |u / t| ^ s) :
    |re (u, v) - r (u, v)| ≤ C * R ^ 2 / (1 - s) * ε * |u| ^ (3 : ℕ) := by
  have hu : u < 0 := huv.trans_lt hv
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  have hβ : 0 < 1 - s := by linarith
  let δr := fun q => re q - r q
  have hδ : ContDiffOn ℝ 2 δr D := hre.sub hr
  have hcont : ContinuousOn (fun t => partialV D δr (u, t)) (Icc u v) :=
    (contDiffOn_partialV (n := 1) hδ hD).continuousOn.comp (by fun_prop) hseg
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) huv
  have hbound (t : ℝ) (ht : t ∈ Icc u v) :
      |partialV D δr (u, t)| ≤ (C * R ^ 2 * |u| ^ (2 + s)) * ε * |t| ^ ((1 - s) - 1) := by
    have ht0 : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hv).ne
    have hsq : r (u, t) ^ 2 ≤ R ^ 2 * |u| ^ (2 : ℕ) := by
      have h := hrad t ht
      have hpos : 0 ≤ R * |u| := by positivity
      calc
        r (u, t) ^ 2 = |r (u, t)| ^ 2 := (sq_abs _).symm
        _ ≤ (R * |u|) ^ 2 := (sq_le_sq₀ (abs_nonneg _) hpos).mpr h
        _ = _ := mul_pow _ _ _
    have hpow : |u / t| ^ s = |u| ^ s * |t| ^ (-s) := by
      rw [abs_div, Real.div_rpow (abs_nonneg u) (abs_nonneg t),
        Real.rpow_neg (abs_nonneg t), div_eq_mul_inv]
    calc
      _ ≤ C * ε * r (u, t) ^ 2 * |u / t| ^ s := hIe t ht
      _ ≤ C * ε * (R ^ 2 * |u| ^ (2 : ℕ)) * |u / t| ^ s := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.rpow_nonneg (abs_nonneg _) _)
      _ = (C * R ^ 2 * |u| ^ (2 + s)) * ε * |t| ^ ((1 - s) - 1) := by
        rw [hpow, Real.rpow_add hu0]
        simp only [show (1 - s) - 1 = -s by ring, Real.rpow_two]
        ring
  have hInt := o2J2_integralBound huv hv hβ (by positivity : 0 ≤ C * R ^ 2 * |u| ^ (2 + s))
    hε hint hbound
  have hFTC := Energy2.integral_partialV_segment hD (hδ.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  have hzero : δr (u, u) = 0 := sub_eq_zero.mpr hcenter
  rw [hzero, sub_zero] at hFTC
  have hpow3 : |u| ^ (2 + s) * |u| ^ (1 - s) = |u| ^ (3 : ℕ) := by
    rw [← Real.rpow_add hu0, show (2 + s) + (1 - s) = 3 by ring]
    norm_num
  calc
    _ = |∫ t in u..v, partialV D δr (u, t)| := congrArg abs hFTC.symm
    _ ≤ ∫ t in u..v, |partialV D δr (u, t)| := intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ (C * R ^ 2 * |u| ^ (2 + s)) * ε / (1 - s) * |u| ^ (1 - s) := hInt
    _ = C * R ^ 2 / (1 - s) * ε * (|u| ^ (2 + s) * |u| ^ (1 - s)) := by ring
    _ = _ := by rw [hpow3]

end CriticalCollapse.O2Chain
