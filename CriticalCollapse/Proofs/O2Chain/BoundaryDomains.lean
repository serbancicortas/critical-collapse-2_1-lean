module

public import CriticalCollapse.Proofs.O2Chain.RadiusIntegration
public import CriticalCollapse.Proofs.O2Chain.BoundaryEstimate

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-RI-L1 (RR-O2 §3.4): integrate the actual radius
jet difference from its common centre value while retaining a separate,
fixed derivative domain for each solution. -/
theorem o2RiL1_integratedRadius_domains
    {D De : Set (ℝ × ℝ)} {r re : ℝ × ℝ → ℝ} {u v B R ε s : ℝ}
    (hD : UniqueDiffOn ℝ D) (hDe : UniqueDiffOn ℝ De)
    (hr : ContDiffOn ℝ 2 r D) (hre : ContDiffOn ℝ 2 re De)
    (huv : u ≤ v) (hv : v < 0) (hs : s < 1)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hseg : ∀ t ∈ Icc u v, (u, t) ∈ D)
    (hsege : ∀ t ∈ Icc u v, (u, t) ∈ De)
    (hcenter : re (u, u) = r (u, u))
    (hrad : ∀ t ∈ Icc u v, |r (u, t)| ≤ R * |u|)
    (hIe : ∀ t ∈ Icc u v,
      |partialV De re (u, t) - partialV D r (u, t)| ≤
        B * ε * r (u, t) ^ 2 * |u / t| ^ s) :
    |re (u, v) - r (u, v)| ≤ B * R ^ 2 / (1 - s) * ε * |u| ^ (3 : ℕ) := by
  have hu : u < 0 := huv.trans_lt hv
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  have hβ : 0 < 1 - s := by linarith
  have hcr : ContinuousOn (fun t => partialV D r (u, t)) (Icc u v) :=
    (contDiffOn_partialV (n := 1) hr hD).continuousOn.comp (by fun_prop) hseg
  have hce : ContinuousOn (fun t => partialV De re (u, t)) (Icc u v) :=
    (contDiffOn_partialV (n := 1) hre hDe).continuousOn.comp (by fun_prop) hsege
  have hbound (t : ℝ) (ht : t ∈ Icc u v) :
      |partialV De re (u, t) - partialV D r (u, t)| ≤
        (B * R ^ 2 * |u| ^ (2 + s)) * ε * |t| ^ ((1 - s) - 1) := by
    have ht0 : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hv).ne
    have hsq : r (u, t) ^ 2 ≤ R ^ 2 * |u| ^ (2 : ℕ) := by
      have hh := pow_le_pow_left₀ (abs_nonneg (r (u, t))) (hrad t ht) 2
      simpa only [sq_abs, mul_pow] using hh
    have hpow : |u / t| ^ s = |u| ^ s * |t| ^ (-s) := by
      rw [abs_div, Real.div_rpow (abs_nonneg u) (abs_nonneg t),
        Real.rpow_neg (abs_nonneg t), div_eq_mul_inv]
    calc
      _ ≤ B * ε * r (u, t) ^ 2 * |u / t| ^ s := hIe t ht
      _ ≤ B * ε * (R ^ 2 * |u| ^ (2 : ℕ)) * |u / t| ^ s := by gcongr
      _ = _ := by
        rw [hpow, Real.rpow_add hu0]
        simp only [show (1 - s) - 1 = -s by ring, Real.rpow_two]
        ring
  have hInt := o2J2_integralBound huv hv hβ
    (by positivity : 0 ≤ B * R ^ 2 * |u| ^ (2 + s)) hε
    ((hce.sub hcr).intervalIntegrable_of_Icc huv) hbound
  have hFTC := Energy2.integral_partialV_segment hD (hr.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  have hFTCe := Energy2.integral_partialV_segment hDe (hre.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hsege)
  have hdelta : (∫ t in u..v, partialV De re (u, t) - partialV D r (u, t)) =
      re (u, v) - r (u, v) := by
    rw [intervalIntegral.integral_sub (hce.intervalIntegrable_of_Icc huv)
      (hcr.intervalIntegrable_of_Icc huv), hFTCe, hFTC, hcenter]
    ring
  have hpow3 : |u| ^ (2 + s) * |u| ^ (1 - s) = |u| ^ (3 : ℕ) := by
    rw [← Real.rpow_add hu0, show (2 + s) + (1 - s) = 3 by ring]
    norm_num
  calc
    _ = |∫ t in u..v, partialV De re (u, t) - partialV D r (u, t)| := congrArg abs hdelta.symm
    _ ≤ ∫ t in u..v, |partialV De re (u, t) - partialV D r (u, t)| :=
      intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ (B * R ^ 2 * |u| ^ (2 + s)) * ε / (1 - s) * |u| ^ (1 - s) := hInt
    _ = B * R ^ 2 / (1 - s) * ε * (|u| ^ (2 + s) * |u| ^ (1 - s)) := by ring
    _ = _ := by rw [hpow3]

/-- Graph node O2-RI-L1 (RR-O2 §3.4, D-ell): the exact Raychaudhuri
split for two actual C² solutions with their own fixed derivative domains.
This statement needs no identification or restriction of those domains. -/
theorem o2RiL1_split_domains
    {Λ : ℝ} {D De : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ω2e re φe) (hp : p ∈ D) (hpe : p ∈ De)
    (hd : partialV D r p ≠ 0) (hde : partialV De re p ≠ 0) (ε : ℝ) :
    partialV De (fun q => Real.log (Model2.renormLapse De Ω2e re q)) p -
        (1 - ε) ^ 2 * partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q)) p =
      (re p / partialV De re p - r p / partialV D r p) * (partialV De φe p) ^ 2 +
      (r p / partialV D r p) * (partialV De φe p - (1 - ε) * partialV D φ p) *
        (partialV De φe p + (1 - ε) * partialV D φ p) := by
  rw [Ident.pDvLogGamma_fst hSole hpe hde, Ident.pDvLogGamma_fst hSol hp hd]
  convert o2RiL1_quotientSplit (re p / partialV De re p) (r p / partialV D r p)
    (partialV De φe p) (partialV D φ p) ε using 1 <;> ring

end CriticalCollapse.O2Chain
