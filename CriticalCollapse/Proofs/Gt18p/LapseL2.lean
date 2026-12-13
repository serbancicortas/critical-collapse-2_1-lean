module

public import CriticalCollapse.Proofs.Gt18p.GeometryBounds
public import CriticalCollapse.Proofs.Gt18p.LapseCoefficient

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set DoubleNull

/-- Graph node GT-18p#delta-geometry-log-estimates:
monotonicity of integration on the actual truncated past triangle. -/
theorem past_integral_mono {s d : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (CentreExt.centreTriangle 0 d))
    (hg : ContinuousOn g (CentreExt.centreTriangle 0 d))
    (hle : ∀ p ∈ pastTriangle s d, f p ≤ g p) :
    (∫ u in 0..s, ∫ v in u..d, f (u, v)) ≤ ∫ u in 0..s, ∫ v in u..d, g (u, v) := by
  apply intervalIntegral.integral_mono_on hs (past_inner_integrable hs hsd hf) (past_inner_integrable hs hsd hg)
  intro u hu
  have hm : MapsTo (fun v => (u, v)) (Icc u d) (CentreExt.centreTriangle 0 d) := by
    intro v hv
    exact ⟨hu.1, hv.1, hv.2⟩
  apply intervalIntegral.integral_mono_on (hu.2.trans hsd)
    ((hf.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc (hu.2.trans hsd))
    ((hg.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc (hu.2.trans hsd))
  intro v hv
  exact hle (u, v) ⟨hu.1, hu.2, hv.1, hv.2⟩

/-- Graph node GT-18p#delta-geometry-log-estimates:
the area bound on `Δ_s`, with a nonnegative constant integrand. -/
theorem past_integral_const_le {s d A : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d) (hA : 0 ≤ A) :
    (∫ u in 0..s, ∫ _v in u..d, A) ≤ A * d ^ 2 := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hleft : IntervalIntegrable (fun u => (d - u) * A) MeasureTheory.volume 0 s :=
    (continuous_const.sub continuous_id |>.mul continuous_const).intervalIntegrable 0 s
  have hi := intervalIntegral.integral_mono_on hs hleft intervalIntegrable_const
    (g := fun _ => d * A) (fun u hu => mul_le_mul_of_nonneg_right (by linarith [hu.1]) hA)
  rw [intervalIntegral.integral_const] at hi
  have hm := mul_le_mul_of_nonneg_right hsd (mul_nonneg (hs.trans hsd) hA)
  simp only [sub_zero, smul_eq_mul] at hi
  nlinarith

/-- Graph node GT-18p#delta-geometry-log-estimates:
the exact log-lapse source has a uniform quadratic bound by the two scalar first
differences and the log-lapse difference. -/
theorem gt18p_lapse_source_sq_bound {Λ d : ℝ}
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₁ r₁ φ₁)
    (h₂ : IsDoubleNullSolution 2 Λ (CentreExt.centreTriangle 0 d) Ω₂ r₂ φ₂) :
    ∃ Q ≥ 0, ∀ p ∈ CentreExt.centreTriangle 0 d,
      lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p ^ 2 ≤
        Q * (partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p ^ 2 +
          partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p ^ 2 +
          (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := gt18p_lapse_source_bound h₁ h₂
  refine ⟨3 * C ^ 2, by positivity, ?_⟩
  intro p hp
  have hb := hbound p hp
  let a := |partialU (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p|
  let b := |partialV (CentreExt.centreTriangle 0 d) (delta φ₁ φ₂) p|
  let z := |Real.log (Ω₁ p) - Real.log (Ω₂ p)|
  have hsum : (a + b + z) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - z), sq_nonneg (b - z)]
  have hs : lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p ^ 2 ≤ (C * (a + b + z)) ^ 2 := by
    change |lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p| ≤ C * (a + b + z) at hb
    have ht := mul_self_le_mul_self (abs_nonneg (lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p)) hb
    nlinarith [sq_abs (lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ p)]
  calc
    _ ≤ C ^ 2 * (a + b + z) ^ 2 := by simpa only [mul_pow] using hs
    _ ≤ C ^ 2 * (3 * (a ^ 2 + b ^ 2 + z ^ 2)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg C)
    _ = _ := by simp only [a, b, z, sq_abs]; ring

/-- Graph node GT-18p#delta-geometry-log-estimates:
the actual outgoing log-lapse derivative satisfies a bulk `L²` estimate.
The explicit fourth power of the width is stronger than the stated second power
when the local triangle width is at most one. -/
theorem gt18p_lapse_L2 {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ s ∈ Icc 0 d,
      (∫ u in 0..s, ∫ v in u..d,
        partialV (CentreExt.centreTriangle 0 d)
          (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) ≤
      K * d * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d +
        K * d ^ 4 * logLapseMax Ω₁ Ω₂ s d ^ 2 := by
  let D := CentreExt.centreTriangle 0 d
  let F := lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂
  let E := fun p => r₁ p * (partialU D (delta φ₁ φ₂) p ^ 2 + partialV D (delta φ₁ φ₂) p ^ 2)
  obtain ⟨c, hc, hlower⟩ := gt18p_radius_lower hd h.left h.regular_left h.radius_left_positive
  obtain ⟨Q, hQ, hforce⟩ := gt18p_lapse_source_sq_bound h.left h.right
  have hQc : 0 ≤ Q / c := div_nonneg hQ hc.le
  let K := Q / c + Q
  have hK : 0 ≤ K := add_nonneg hQc hQ
  have hK₁ : Q / c ≤ K := le_add_of_nonneg_right hQ
  have hK₂ : Q ≤ K := le_add_of_nonneg_left hQc
  have hFc : ContinuousOn F D := continuousOn_lapseSource h.left h.right
  have hψ := h.left.2.2.2.2.1.sub h.right.2.2.2.2.1
  have huc := (contDiffOn_partialU (n := 1) hψ h.left.2.1).continuousOn
  have hvc := (contDiffOn_partialV (n := 1) hψ h.left.2.1).continuousOn
  have hEc : ContinuousOn E D := h.left.2.2.2.1.continuousOn.mul ((huc.pow 2).add (hvc.pow 2))
  have hωc := (h.left.2.2.1.log (fun p hp => (h.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
    (h.right.2.2.1.log (fun p hp => (h.right.2.2.2.2.2.1 p hp).ne')).continuousOn
  refine ⟨K, hK, ?_⟩
  intro s hs
  let M := logLapseMax Ω₁ Ω₂ s d
  have hMb : BddAbove ((fun p => |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) '' pastTriangle s d) :=
    (isCompact_pastTriangle s d).bddAbove_image (hωc.abs.mono (pastTriangle_subset s d))
  have hMn : 0 ≤ M := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ pastTriangle s d := ⟨le_rfl, hs.1, le_rfl, hd.le⟩
    exact (abs_nonneg _).trans (le_csSup hMb ⟨(0, 0), h0, rfl⟩)
  have hpoint : ∀ p ∈ pastTriangle s d,
      (p.2 - p.1) * F p ^ 2 ≤ (Q / c) * E p + Q * d * M ^ 2 := by
    intro p hp
    have hpD := pastTriangle_subset s d hp
    have hg : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp.2.2.1
    have hgd : p.2 - p.1 ≤ d := by linarith [hp.1, hp.2.2.2]
    have hgr : p.2 - p.1 ≤ r₁ p / c := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hlower p hpD)
    have hm : |Real.log (Ω₁ p) - Real.log (Ω₂ p)| ≤ M := le_csSup hMb ⟨p, hp, rfl⟩
    have hm2 : (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 ≤ M ^ 2 := by
      have ht := mul_self_le_mul_self (abs_nonneg (Real.log (Ω₁ p) - Real.log (Ω₂ p))) hm
      nlinarith [sq_abs (Real.log (Ω₁ p) - Real.log (Ω₂ p))]
    have h₁ := mul_le_mul_of_nonneg_left (hforce p hpD) hg
    have h₂ := mul_le_mul_of_nonneg_right hgr
      (mul_nonneg hQ (add_nonneg (sq_nonneg (partialU D (delta φ₁ φ₂) p))
        (sq_nonneg (partialV D (delta φ₁ φ₂) p))))
    have h₃ : Q * (p.2 - p.1) * (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 ≤ Q * d * M ^ 2 := by
      gcongr
    calc
      _ ≤ (p.2 - p.1) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2 + (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2)) := h₁
      _ = (p.2 - p.1) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2)) + Q * (p.2 - p.1) *
          (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 := by ring
      _ ≤ (r₁ p / c) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2)) + Q * d * M ^ 2 := add_le_add h₂ h₃
      _ = _ := by dsimp [E]; ring
  have hforceInt := past_integral_mono hs.1 hs.2
    ((continuous_snd.sub continuous_fst).continuousOn.mul (hFc.pow 2))
    ((hEc.const_mul (Q / c)).add continuousOn_const) hpoint
  change (∫ u in 0..s, ∫ v in u..d, (v - u) * F (u, v) ^ 2) ≤
    ∫ u in 0..s, ∫ v in u..d, ((Q / c) * E (u, v) + Q * d * M ^ 2) at hforceInt
  rw [past_integral_add hs.1 hs.2 (hEc.const_mul (Q / c)) continuousOn_const] at hforceInt
  simp only [intervalIntegral.integral_const_mul] at hforceInt
  have harea := past_integral_const_le hs.1 hs.2 (mul_nonneg (mul_nonneg hQ hd.le) (sq_nonneg M))
  have hbulk : 0 ≤ scalarBulk D r₁ (delta φ₁ φ₂) s d := by
    apply intervalIntegral.integral_nonneg hs.1
    intro u hu
    apply intervalIntegral.integral_nonneg (hu.2.trans hs.2)
    intro v hv
    exact mul_nonneg (h.regular_left.radiusNonneg (u, v) ⟨hu.1, hv.1, hv.2⟩)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hforceBound : (∫ u in 0..s, ∫ v in u..d, (v - u) * F (u, v) ^ 2) ≤
      (Q / c) * scalarBulk D r₁ (delta φ₁ φ₂) s d + Q * d ^ 3 * M ^ 2 := by
    calc
      _ ≤ (Q / c) * (∫ u in 0..s, ∫ v in u..d, E (u, v)) +
          (∫ u in 0..s, ∫ v in u..d, Q * d * M ^ 2) := by
            simpa only [intervalIntegral.integral_const_mul] using hforceInt
      _ ≤ _ := by dsimp [scalarBulk, E]; nlinarith [harea]
  have hvol := volterra_gap_L2_triangle hs.1 hs.2 hd hFc
  have hactual : (∫ u in 0..s, ∫ v in u..d,
      partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2) =
      ∫ u in 0..s, ∫ v in u..d, incomingIntegral F (u, v) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (hu.2.trans hs.2)] at hv
    change partialV D (delta (fun q => Real.log (Ω₁ q)) (fun q => Real.log (Ω₂ q))) (u, v) ^ 2 =
      incomingIntegral F (u, v) ^ 2
    rw [gt18p_lapse_volterra hd h (show (u, v) ∈ D from ⟨hu.1, hv.1, hv.2⟩)]
  rw [hactual]
  have hcoeff₁ := mul_le_mul_of_nonneg_right hK₁ (mul_nonneg hd.le hbulk)
  have hcoeff₂ := mul_le_mul_of_nonneg_right hK₂ (mul_nonneg (pow_nonneg hd.le 4) (sq_nonneg M))
  have hm := mul_le_mul_of_nonneg_left hforceBound hd.le
  nlinarith [hvol]

/-- Graph node GT-18p#delta-geometry-log-estimates:
the gap-weighted bulk norm of the exact log-lapse source is controlled by scalar
bulk energy and the log-lapse supremum, with explicit width power. -/
theorem gt18p_lapse_forcing_energy {Λ d : ℝ} (hd : 0 < d)
    {Ω₁ Ω₂ r₁ r₂ φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h : CentreComparison Λ d Ω₁ Ω₂ r₁ r₂ φ₁ φ₂) :
    ∃ K ≥ 0, ∀ s ∈ Icc 0 d,
      (∫ u in 0..s, ∫ v in u..d, (v - u) *
        lapseSource (CentreExt.centreTriangle 0 d) Λ Ω₁ Ω₂ φ₁ φ₂ (u, v) ^ 2) ≤
      K * scalarBulk (CentreExt.centreTriangle 0 d) r₁ (delta φ₁ φ₂) s d +
        K * d ^ 3 * logLapseMax Ω₁ Ω₂ s d ^ 2 := by
  let D := CentreExt.centreTriangle 0 d
  let F := lapseSource D Λ Ω₁ Ω₂ φ₁ φ₂
  let E := fun p => r₁ p * (partialU D (delta φ₁ φ₂) p ^ 2 + partialV D (delta φ₁ φ₂) p ^ 2)
  obtain ⟨c, hc, hlower⟩ := gt18p_radius_lower hd h.left h.regular_left h.radius_left_positive
  obtain ⟨Q, hQ, hforce⟩ := gt18p_lapse_source_sq_bound h.left h.right
  have hQc : 0 ≤ Q / c := div_nonneg hQ hc.le
  let K := Q / c + Q
  have hK : 0 ≤ K := add_nonneg hQc hQ
  have hK₁ : Q / c ≤ K := le_add_of_nonneg_right hQ
  have hK₂ : Q ≤ K := le_add_of_nonneg_left hQc
  have hFc : ContinuousOn F D := continuousOn_lapseSource h.left h.right
  have hψ := h.left.2.2.2.2.1.sub h.right.2.2.2.2.1
  have huc := (contDiffOn_partialU (n := 1) hψ h.left.2.1).continuousOn
  have hvc := (contDiffOn_partialV (n := 1) hψ h.left.2.1).continuousOn
  have hEc : ContinuousOn E D := h.left.2.2.2.1.continuousOn.mul ((huc.pow 2).add (hvc.pow 2))
  have hωc := (h.left.2.2.1.log (fun p hp => (h.left.2.2.2.2.2.1 p hp).ne')).continuousOn.sub
    (h.right.2.2.1.log (fun p hp => (h.right.2.2.2.2.2.1 p hp).ne')).continuousOn
  refine ⟨K, hK, ?_⟩
  intro s hs
  let M := logLapseMax Ω₁ Ω₂ s d
  have hMb : BddAbove ((fun p => |Real.log (Ω₁ p) - Real.log (Ω₂ p)|) '' pastTriangle s d) :=
    (isCompact_pastTriangle s d).bddAbove_image (hωc.abs.mono (pastTriangle_subset s d))
  have hMn : 0 ≤ M := by
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ pastTriangle s d := ⟨le_rfl, hs.1, le_rfl, hd.le⟩
    exact (abs_nonneg _).trans (le_csSup hMb ⟨(0, 0), h0, rfl⟩)
  have hpoint : ∀ p ∈ pastTriangle s d,
      (p.2 - p.1) * F p ^ 2 ≤ (Q / c) * E p + Q * d * M ^ 2 := by
    intro p hp
    have hpD := pastTriangle_subset s d hp
    have hg : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp.2.2.1
    have hgd : p.2 - p.1 ≤ d := by linarith [hp.1, hp.2.2.2]
    have hgr : p.2 - p.1 ≤ r₁ p / c := (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hlower p hpD)
    have hm : |Real.log (Ω₁ p) - Real.log (Ω₂ p)| ≤ M := le_csSup hMb ⟨p, hp, rfl⟩
    have hm2 : (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 ≤ M ^ 2 := by
      have ht := mul_self_le_mul_self (abs_nonneg (Real.log (Ω₁ p) - Real.log (Ω₂ p))) hm
      nlinarith [sq_abs (Real.log (Ω₁ p) - Real.log (Ω₂ p))]
    have h₁ := mul_le_mul_of_nonneg_left (hforce p hpD) hg
    have h₂ := mul_le_mul_of_nonneg_right hgr
      (mul_nonneg hQ (add_nonneg (sq_nonneg (partialU D (delta φ₁ φ₂) p))
        (sq_nonneg (partialV D (delta φ₁ φ₂) p))))
    have h₃ : Q * (p.2 - p.1) * (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 ≤ Q * d * M ^ 2 := by
      gcongr
    calc
      _ ≤ (p.2 - p.1) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2 + (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2)) := h₁
      _ = (p.2 - p.1) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2)) + Q * (p.2 - p.1) *
          (Real.log (Ω₁ p) - Real.log (Ω₂ p)) ^ 2 := by ring
      _ ≤ (r₁ p / c) * (Q * (partialU D (delta φ₁ φ₂) p ^ 2 +
          partialV D (delta φ₁ φ₂) p ^ 2)) + Q * d * M ^ 2 := add_le_add h₂ h₃
      _ = _ := by dsimp [E]; ring
  have hforceInt := past_integral_mono hs.1 hs.2
    ((continuous_snd.sub continuous_fst).continuousOn.mul (hFc.pow 2))
    ((hEc.const_mul (Q / c)).add continuousOn_const) hpoint
  change (∫ u in 0..s, ∫ v in u..d, (v - u) * F (u, v) ^ 2) ≤
    ∫ u in 0..s, ∫ v in u..d, ((Q / c) * E (u, v) + Q * d * M ^ 2) at hforceInt
  rw [past_integral_add hs.1 hs.2 (hEc.const_mul (Q / c)) continuousOn_const] at hforceInt
  simp only [intervalIntegral.integral_const_mul] at hforceInt
  have harea := past_integral_const_le hs.1 hs.2 (mul_nonneg (mul_nonneg hQ hd.le) (sq_nonneg M))
  have hbulk : 0 ≤ scalarBulk D r₁ (delta φ₁ φ₂) s d := by
    apply intervalIntegral.integral_nonneg hs.1
    intro u hu
    apply intervalIntegral.integral_nonneg (hu.2.trans hs.2)
    intro v hv
    exact mul_nonneg (h.regular_left.radiusNonneg (u, v) ⟨hu.1, hv.1, hv.2⟩)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hforceBound : (∫ u in 0..s, ∫ v in u..d, (v - u) * F (u, v) ^ 2) ≤
      (Q / c) * scalarBulk D r₁ (delta φ₁ φ₂) s d + Q * d ^ 3 * M ^ 2 := by
    calc
      _ ≤ (Q / c) * (∫ u in 0..s, ∫ v in u..d, E (u, v)) +
          (∫ u in 0..s, ∫ v in u..d, Q * d * M ^ 2) := by
            simpa only [intervalIntegral.integral_const_mul] using hforceInt
      _ ≤ _ := by dsimp [scalarBulk, E]; nlinarith [harea]
  have hcoeff₁ := mul_le_mul_of_nonneg_right hK₁ hbulk
  have hcoeff₂ := mul_le_mul_of_nonneg_right hK₂ (mul_nonneg (pow_nonneg hd.le 3) (sq_nonneg M))
  exact hforceBound.trans (by nlinarith)

end Gt18p
end CriticalCollapse
