module

public import CriticalCollapse.Proofs.O2Chain.ChartProducts
public import CriticalCollapse.Proofs.O2Chain.LogMoment

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3, gamma part): the two actual
bootstrap logarithms imply the lapse-product logarithm with the exact
epsilon-chart correction. Positivity and the source ordering |v|<=|u|
are sufficient; no estimate for the lapse difference is assumed. -/
theorem o2Mj_lapseLog_from_charts
    {D : Set (ℝ × ℝ)} {Ω2 r Ω2e re : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (n : ℕ) (hn : 4 ≤ n) (c ε A : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : 0 ≤ A)
    (hu : p.1 < 0) (hv : p.2 < 0) (hu1 : |p.1| ≤ 1) (hvu : |p.2| ≤ |p.1|)
    (hΩ : 0 < Ω2 p) (hΩe : 0 < Ω2e p)
    (hr : 0 < partialV D r p) (hre : 0 < partialV D re p)
    (hγ : |Real.log (Model2.renormLapse D Ω2e re p) -
      Real.log (Model2.renormLapse D Ω2 r p)| ≤ A * ε * (1 + Real.log (1 / |p.1|)))
    (hm : |Real.log (chartVPartial (1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
        (((1 - ε) * c) ^ 2) D re p) - Real.log (chartVPartial n (c ^ 2) D r p)| ≤
          A * ε * (1 + Real.log (1 / |p.1|))) :
    |Real.log (Ω2e p) - Real.log (Ω2 p)| ≤
      (2 * A + 4 * (n : ℝ) + 2) * ε * (1 + Real.log (1 / |p.2|)) := by
  let ne := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
  let ellu := 1 + Real.log (1 / |p.1|)
  let ellv := 1 + Real.log (1 / |p.2|)
  have hu0 : 0 < |p.1| := abs_pos.mpr hu.ne
  have hv0 : 0 < |p.2| := abs_pos.mpr hv.ne
  have hellu : 1 ≤ ellu := by
    dsimp [ellu]
    have hh := Real.log_nonneg ((le_div_iff₀ hu0).mpr (by simpa using hu1))
    linarith only [hh]
  have hell : ellu ≤ ellv := by
    dsimp [ellu, ellv]
    exact add_le_add le_rfl (Real.log_le_log (one_div_pos.mpr hu0)
      (one_div_le_one_div_of_le hv0 hvu))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hratio := o2C2w_logChartRatio n hn c ε hc hε hε1
  have hne : 0 < ne := hratio.1
  have hchart := o2Id_sourceChartIdentity (D := D) (r := r) (re := re) (p := p)
    n ne c ε hn0 hne hv hr hre
  have hcommon : Real.log (chartVPartial n (c ^ 2) D re p) -
      Real.log (chartVPartial n (c ^ 2) D r p) =
        Real.log (partialV D re p) - Real.log (partialV D r p) := by
    unfold chartVPartial
    have hj : 0 < 2 * (n : ℝ) * |p.2| ^ (c ^ 2) := by positivity
    rw [Real.log_mul hj.ne' hre.ne', Real.log_mul hj.ne' hr.ne']
    ring
  rw [hcommon] at hchart
  have hlogΩ : Real.log (Ω2e p) - Real.log (Ω2 p) =
      (Real.log (Model2.renormLapse D Ω2e re p) - Real.log (Model2.renormLapse D Ω2 r p)) +
        (Real.log (partialV D re p) - Real.log (partialV D r p)) := by
    unfold Model2.renormLapse
    rw [Real.log_div hΩe.ne' hre.ne', Real.log_div hΩ.ne' hr.ne']
    ring
  have hL : 0 ≤ ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) := by
    have hh := Real.log_nonneg ((le_div_iff₀ hv0).mpr (by simpa using hvu.trans hu1))
    exact mul_nonneg (mul_nonneg (mul_nonneg hε (by linarith)) (sq_nonneg c)) hh
  have hq := o2J2_positiveGap n hn c hc
  have hLb : ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) ≤ 2 * ε * ellv := by
    have hqmul := mul_le_mul_of_nonneg_left hq.2.1.le
      (mul_nonneg hε (by linarith : 0 ≤ 2 - ε))
    have hle : ε * (2 - ε) * c ^ 2 ≤ 2 * ε := by
      nlinarith only [hqmul, sq_nonneg ε]
    have hellv : 0 ≤ Real.log (1 / |p.2|) := by dsimp [ellv] at hell; linarith
    have hh := mul_le_mul_of_nonneg_right hle hellv
    dsimp [ellv]
    nlinarith only [hh, hε]
  have hm' : |Real.log (partialV D re p) - Real.log (partialV D r p)| ≤
      A * ε * ellu + 4 * (n : ℝ) * ε + 2 * ε * ellv := by
    have heq : Real.log (partialV D re p) - Real.log (partialV D r p) =
      (Real.log (chartVPartial ne (((1 - ε) * c) ^ 2) D re p) -
        Real.log (chartVPartial n (c ^ 2) D r p)) - Real.log (ne / n) -
          ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|) := by linarith only [hchart]
    rw [heq]
    let m := Real.log (chartVPartial ne (((1 - ε) * c) ^ 2) D re p) -
      Real.log (chartVPartial n (c ^ 2) D r p)
    let z := Real.log (ne / n)
    let L := ε * (2 - ε) * c ^ 2 * Real.log (1 / |p.2|)
    have htri : |m - z - L| ≤ |m| + |z| + |L| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have hnlog : |Real.log (ne / n)| ≤ 4 * (n : ℝ) * ε := hratio.2
    rw [abs_of_nonneg (show 0 ≤ L from hL)] at htri
    dsimp [m, z, L] at htri
    linarith only [htri, hm, hnlog, hLb]
  rw [hlogΩ]
  have htri := (abs_add_le _ _).trans (add_le_add hγ hm')
  have hAell := mul_le_mul_of_nonneg_left hell (mul_nonneg hA hε)
  have hnε := mul_nonneg (by positivity : 0 ≤ 4 * (n : ℝ)) hε
  have hnell := mul_le_mul_of_nonneg_left (le_trans hellu hell) hnε
  nlinarith only [htri, hAell, hnell]

/-- Graph node O2-MJ (RR-O2 §4.3, gamma part): a continuous positive
lapse pair with the source logarithmic difference, logarithmic cap, and
background profile has a summable characteristic difference. The source
identity gamma times partialV r = Omega squared makes this exactly the
gamma contribution to J3. No integrated-difference bound is assumed. -/
theorem o2Mj_lapseProductEnergy
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v A B H : ℝ,
      a < 0 → a ≤ Elem.uEps ε → v < 0 → vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) → 0 ≤ A → 0 ≤ B → 0 ≤ H →
      ∀ Ω2 Ω2e : ℝ × ℝ → ℝ,
      ContinuousOn Ω2 (characteristicRegion ((1 - ε) * c) Λ a v) →
      ContinuousOn Ω2e (characteristicRegion ((1 - ε) * c) Λ a v) →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v,
        0 < Ω2 p ∧ 0 < Ω2e p ∧ |p.2| ≤ 1 ∧
        Ω2 p ≤ B * |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) ∧
        ε * (1 + Real.log (1 / |p.2|)) ≤ H ∧
        |Real.log (Ω2e p) - Real.log (Ω2 p)| ≤ A * ε * (1 + Real.log (1 / |p.2|))) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, |Ω2e (s, t) - Ω2 (s, t)|) ≤
        C * Real.exp (A * H) * A * B * ε *
          |a| ^ (c ^ 2 + (2 - c ^ 2 * (c ^ 2 + 1)) / 2 + 1) := by
  have hq := o2J2_positiveGap n hn c hc
  have hgain : 0 < c ^ 2 + (2 - c ^ 2 * (c ^ 2 + 1)) * (0 + 1 / 2) + 1 := by
    linarith [hq.1, hq.2.2]
  obtain ⟨Cm, hCm, hmoment⟩ := o2Mj_characteristicLogMoment n hn c Λ (c ^ 2) 0
    hΛ hc (by norm_num) hgain
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  refine ⟨2 * (n : ℝ) * Cm, by positivity, ?_⟩
  intro ε hε a v A B H ha haε hv hstart hterminal hA hB hH Ω2 Ω2e hΩ hΩe hpoint
  have hε0 : 0 ≤ ε := hε.1.le
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  let R := characteristicRegion ((1 - ε) * c) Λ a v
  let μ := (volume.prod volume).restrict R
  let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
  let ell := fun t : ℝ => 1 + Real.log (1 / |t|)
  let f := fun p : ℝ × ℝ => j p.2 * |p.1| ^ (c ^ 2) * ell p.2
  have hRc := o2Mj_characteristicCompact hqe hΛ ha hv
  have hb := o2Mj_characteristicEndpoint hqe hΛ hv
  have hs0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.1| :=
    abs_pos.mpr (hp.2.1.trans_lt hb).ne
  have ht0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.2| :=
    abs_pos.mpr (hp.2.2.2.trans_lt hv).ne
  have hS : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ (c ^ 2)) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (hs0 p hp).ne')
  have hJ : ContinuousOn (fun p : ℝ × ℝ => j p.2) R :=
    (continuous_snd.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (ht0 p hp).ne')).const_mul _
  have hell : ContinuousOn (fun p : ℝ × ℝ => ell p.2) R :=
    continuousOn_const.add ((continuousOn_const.div continuous_snd.abs.continuousOn
      (fun p hp => (ht0 p hp).ne')).log (fun p hp => (one_div_pos.mpr (ht0 p hp)).ne'))
  have hf : ContinuousOn f R := (hJ.mul hS).mul hell
  have hdiff : ContinuousOn (fun p => |Ω2e p - Ω2 p|) R := (hΩe.sub hΩ).abs
  let K := 2 * (n : ℝ) * Real.exp (A * H) * A * B * ε
  have hi : (∫ p, |Ω2e p - Ω2 p| ∂μ) ≤ K * ∫ p, f p ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hdiff.integrableOn_compact hRc) ((hf.const_mul K).integrableOn_compact hRc)
    filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
    obtain ⟨hpos, hpose, ht1, hprofile, hcap, hlog⟩ := hpoint p hp
    have hell0 : 0 ≤ ell p.2 := by
      have hh := Real.log_nonneg ((le_div_iff₀ (ht0 p hp)).mpr (by simpa using ht1))
      dsimp [ell]; linarith only [hh]
    have habs : |Real.log (Ω2e p) - Real.log (Ω2 p)| ≤ A * H :=
      hlog.trans (by nlinarith only [mul_le_mul_of_nonneg_left hcap hA])
    have hexp := o2M2_expDifference (Real.log (Ω2e p) - Real.log (Ω2 p)) (A * H)
      (mul_nonneg hA hH) habs
    have hidentity : Ω2e p - Ω2 p = Ω2 p *
        (Real.exp (Real.log (Ω2e p) - Real.log (Ω2 p)) - 1) := by
      rw [Real.exp_sub, Real.exp_log hpose, Real.exp_log hpos]
      field_simp
    have hraw : |Ω2e p - Ω2 p| ≤
        (B * |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2))) *
          (Real.exp (A * H) * (A * ε * ell p.2)) := by
      rw [hidentity, abs_mul, abs_of_pos hpos]
      exact mul_le_mul hprofile (hexp.trans (mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le))
        (abs_nonneg _) (by positivity)
    have hjid : |p.2| ^ (-(c ^ 2)) = 2 * (n : ℝ) * j p.2 := by
      dsimp [j]
      rw [hc]
      have he : -(1 - 1 / (2 * (n : ℝ))) = 1 / (2 * (n : ℝ)) - 1 := by ring
      rw [he]
      field_simp
    rw [hjid] at hraw
    convert hraw using 1 <;> dsimp [K, f] <;> ring
  change (∫ p in R, _ ∂(volume.prod volume)) ≤ K * (∫ p in R, f p ∂(volume.prod volume)) at hi
  rw [o2Mj_characteristicIntegral hqe hΛ ha hv _ hdiff,
    o2Mj_characteristicIntegral hqe hΛ ha hv f hf] at hi
  have hm := hmoment ε hε a v ha haε hv hstart hterminal
  simp only [Real.rpow_zero, mul_one, zero_add] at hm
  have hh := hi.trans (mul_le_mul_of_nonneg_left hm (by dsimp [K]; positivity : 0 ≤ K))
  convert hh using 1 <;> dsimp [K] <;> ring

end CriticalCollapse.O2Chain
