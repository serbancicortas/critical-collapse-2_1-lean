module

public import CriticalCollapse.Proofs.O2Chain.CharacteristicDual

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3, T1): a logarithmic vertical
moment on the genuine characteristic region. A half power in V absorbs
the logarithm, leaving an explicit positive horizontal gain. This is
sufficient for the final kappa-star margin without an eta-dependent loss. -/
theorem o2Mj_characteristicLogMoment
    (n : ℕ) (hn : 4 ≤ n) (c Λ d m : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hm : -(1 / 2 : ℝ) < m)
    (hgain : 0 < d + (2 - c ^ 2 * (c ^ 2 + 1)) * (m + 1 / 2) + 1) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v : ℝ,
      a < 0 → a ≤ Elem.uEps ε → v < 0 →
      vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
          |s| ^ d * (|t| ^ (1 / (2 * (n : ℝ)))) ^ m *
            (1 + Real.log (1 / |t|))) ≤
        C * |a| ^ (d + (2 - c ^ 2 * (c ^ 2 + 1)) * (m + 1 / 2) + 1) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith only [hnR]
  have hgain' : 0 < d + (2 - c ^ 2 * (c ^ 2 + 1)) * (m - 1 / 2 + 1) + 1 := by
    convert hgain using 1 <;> ring
  obtain ⟨C0, hC0, hmoment⟩ := o2Mj_characteristicMoment n hn c Λ d (m - 1 / 2)
    hΛ hc (by linarith only [hm]) hgain'
  refine ⟨4 * (n : ℝ) * C0, by positivity, ?_⟩
  intro ε hε a v ha haε hv hstart hterminal
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hb := o2Mj_characteristicEndpoint hqe hΛ hv
  let R := characteristicRegion ((1 - ε) * c) Λ a v
  let μ := (volume.prod volume).restrict R
  let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
  have hRc : IsCompact R := o2Mj_characteristicCompact hqe hΛ ha hv
  have hs0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.1| :=
    abs_pos.mpr (hp.2.1.trans_lt hb).ne
  have ht0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.2| :=
    abs_pos.mpr (hp.2.2.2.trans_lt hv).ne
  have hS : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ d) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (hs0 p hp).ne')
  have hJ : ContinuousOn (fun p : ℝ × ℝ => j p.2) R :=
    (continuous_snd.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (ht0 p hp).ne')).const_mul _
  have hV : ContinuousOn (fun p : ℝ × ℝ => |p.2| ^ (1 / (2 * (n : ℝ)))) R :=
    continuous_snd.abs.continuousOn.rpow_const (fun p hp => Or.inl (ht0 p hp).ne')
  have hVp (r : ℝ) : ContinuousOn (fun p : ℝ × ℝ =>
      (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ r) R :=
    hV.rpow_const (fun p hp => Or.inl (Real.rpow_pos_of_pos (ht0 p hp) _).ne')
  have hlog : ContinuousOn (fun p : ℝ × ℝ => 1 + Real.log (1 / |p.2|)) R :=
    continuousOn_const.add ((continuousOn_const.div continuous_snd.abs.continuousOn
      (fun p hp => (ht0 p hp).ne')).log (fun p hp => (one_div_pos.mpr (ht0 p hp)).ne'))
  have hF : ContinuousOn (fun p : ℝ × ℝ => j p.2 * |p.1| ^ d *
      (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ m * (1 + Real.log (1 / |p.2|))) R :=
    ((hJ.mul hS).mul (hVp m)).mul hlog
  have hG : ContinuousOn (fun p : ℝ × ℝ => j p.2 * |p.1| ^ d *
      (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ (m - 1 / 2)) R :=
    (hJ.mul hS).mul (hVp _)
  have hcomp : (∫ p, j p.2 * |p.1| ^ d *
      (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ m * (1 + Real.log (1 / |p.2|)) ∂μ) ≤
      4 * (n : ℝ) * ∫ p, j p.2 * |p.1| ^ d *
        (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ (m - 1 / 2) ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hF.integrableOn_compact hRc)
      ((hG.const_mul _).integrableOn_compact hRc)
    filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
    have hl := o2C2w_logLoss |p.2| (1 / (4 * (n : ℝ))) (ht0 p hp)
      (by positivity) (by apply (div_le_one (by positivity)).mpr; linarith only [hnR])
    have hpow : |p.2| ^ (-(1 / (4 * (n : ℝ)))) =
        (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    rw [hpow] at hl
    simp only [one_div, inv_inv] at hl
    have hmul := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ j p.2 * |p.1| ^ d * (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ m by dsimp [j]; positivity)
    calc
      _ ≤ (j p.2 * |p.1| ^ d * (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ m) *
        (4 * (n : ℝ) * (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ (-(1 / 2 : ℝ))) := by
          simpa only [one_div] using hmul
      _ = _ := by
        rw [show m - 1 / 2 = m + -(1 / 2 : ℝ) by ring,
          Real.rpow_add (Real.rpow_pos_of_pos (ht0 p hp) _)]
        ring
  change (∫ p in R, _ ∂(volume.prod volume)) ≤
    4 * (n : ℝ) * ∫ p in R, _ ∂(volume.prod volume) at hcomp
  rw [o2Mj_characteristicIntegral hqe hΛ ha hv _ hF,
    o2Mj_characteristicIntegral hqe hΛ ha hv _ hG] at hcomp
  have hm' := hmoment ε hε a v ha haε hv hstart hterminal
  calc
    _ ≤ 4 * (n : ℝ) * (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
        j t * |s| ^ d * (|t| ^ (1 / (2 * (n : ℝ)))) ^ (m - 1 / 2)) := hcomp
    _ ≤ 4 * (n : ℝ) * (C0 * |a| ^
        (d + (2 - c ^ 2 * (c ^ 2 + 1)) * (m - 1 / 2 + 1) + 1)) := by
      exact mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by
      rw [show m - 1 / 2 + 1 = m + 1 / 2 by ring]
      ring

/-- Graph node O2-MJ (RR-O2 §4.3, T1): multiply the actual source
coefficient, du-phi and dV-phi envelopes, retaining both logarithmic
monomials for integration. -/
theorem o2Mj_logProfileProduct {x y q m A B C ε ell t u w : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hell : 0 ≤ ell)
    (ht : |t| ≤ A * ε * ell) (hu : |u| ≤ B / x)
    (hw : |w| ≤ C * (y ^ m * x ^ (-(1 / 2 : ℝ)) + x ^ (q + 1))) :
    |t * u * w| ≤ A * B * C * ε *
      (x ^ (-(3 / 2 : ℝ)) * y ^ m * ell + x ^ q * ell) := by
  have hmul : |t * u * w| ≤ (A * ε * ell) * (B / x) *
      (C * (y ^ m * x ^ (-(1 / 2 : ℝ)) + x ^ (q + 1))) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ht hu (abs_nonneg _) (by positivity)) hw
      (abs_nonneg _) (by positivity)
  have h1 : x ^ (-1 : ℝ) * x ^ (-(1 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hx]
    norm_num
  have h2 : x ^ (-1 : ℝ) * x ^ (q + 1) = x ^ q := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ (A * ε * ell) * (B / x) *
      (C * (y ^ m * x ^ (-(1 / 2 : ℝ)) + x ^ (q + 1))) := hmul
    _ = A * B * C * ε * ((x ^ (-1 : ℝ) * x ^ (-(1 / 2 : ℝ))) * y ^ m * ell +
      (x ^ (-1 : ℝ) * x ^ (q + 1)) * ell) := by rw [Real.rpow_neg_one]; ring
    _ = _ := by rw [h1, h2]

/-- Graph node O2-MJ (RR-O2 §4.3, T1): the logarithmic coefficient
and the two source scalar profiles give a uniform positive power on the
actual characteristic region. The half-power logarithmic loss still leaves
the full reviewed kappa-star spare margin for every n>=4. -/
theorem o2Mj_firstEnergy_power
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v A B F : ℝ,
      -1 ≤ a → a < 0 → a ≤ Elem.uEps ε → v < 0 →
      vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) →
      0 ≤ A → 0 ≤ B → 0 ≤ F →
      ∀ k g h : ℝ × ℝ → ℝ,
      ContinuousOn k (characteristicRegion ((1 - ε) * c) Λ a v) →
      ContinuousOn g (characteristicRegion ((1 - ε) * c) Λ a v) →
      ContinuousOn h (characteristicRegion ((1 - ε) * c) Λ a v) →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v, |p.2| ≤ 1 ∧
        |k p| ≤ A * ε * (1 + Real.log (1 / |p.2|)) ∧ |g p| ≤ B / |p.1| ∧
        |h p| ≤ F * ((|p.2| ^ (1 / (2 * (n : ℝ)))) ^ ((n : ℝ) - 1) *
          |p.1| ^ (-(1 / 2 : ℝ)) + |p.1| ^ (c ^ 2 + 1))) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
            |k (s, t) * g (s, t) * h (s, t)|) ≤
        C * A * B * F * ε *
          |a| ^ ((c ^ 2 + 1 - (2 - c ^ 2 * (c ^ 2 + 1))) / 2) := by
  let β := 2 - c ^ 2 * (c ^ 2 + 1)
  let e := (c ^ 2 + 1 - β) / 2
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := o2J2_positiveGap n hn c hc
  have hβ : β ≤ 23 / 64 := by
    have hlow := (o2Mj_thirdEnergyExponent n hn c hc).2
    dsimp [β]
    linarith only [hlow]
  have he : 0 < e := by dsimp [e]; linarith [hq.1]
  have hbetaN : β * (2 * (n : ℝ)) = c ^ 2 + 2 := by
    dsimp [β]
    rw [hc]
    field_simp
    <;> ring
  have he1 : -(3 / 2 : ℝ) + β * ((n : ℝ) - 1 + 1 / 2) + 1 = e := by
    dsimp [e]
    nlinarith only [hbetaN]
  have he2 : c ^ 2 + β * (0 + 1 / 2) + 1 ≥ e := by
    dsimp [e]
    linarith [hq.1, hq.2.2]
  obtain ⟨C1, hC1, hm1⟩ := o2Mj_characteristicLogMoment n hn c Λ (-(3 / 2))
    ((n : ℝ) - 1) hΛ hc (by linarith only [hnR]) (by rw [he1]; exact he)
  obtain ⟨C2, hC2, hm2⟩ := o2Mj_characteristicLogMoment n hn c Λ (c ^ 2) 0
    hΛ hc (by norm_num) (he.trans_le he2)
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro ε hε a v A B F ha1 ha haε hv hstart hterminal hA hB hF k g h hk hg hh hpoint
  have hε0 : 0 ≤ ε := hε.1.le
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hb := o2Mj_characteristicEndpoint hqe hΛ hv
  let R := characteristicRegion ((1 - ε) * c) Λ a v
  let μ := (volume.prod volume).restrict R
  let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
  let f := fun (d m : ℝ) (p : ℝ × ℝ) => j p.2 * |p.1| ^ d *
    (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ m * (1 + Real.log (1 / |p.2|))
  have hRc : IsCompact R := o2Mj_characteristicCompact hqe hΛ ha hv
  have hs0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.1| :=
    abs_pos.mpr (hp.2.1.trans_lt hb).ne
  have ht0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.2| :=
    abs_pos.mpr (hp.2.2.2.trans_lt hv).ne
  have hJ : ContinuousOn (fun p : ℝ × ℝ => j p.2) R :=
    (continuous_snd.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (ht0 p hp).ne')).const_mul _
  have hV : ContinuousOn (fun p : ℝ × ℝ => |p.2| ^ (1 / (2 * (n : ℝ)))) R :=
    continuous_snd.abs.continuousOn.rpow_const (fun p hp => Or.inl (ht0 p hp).ne')
  have hlog : ContinuousOn (fun p : ℝ × ℝ => 1 + Real.log (1 / |p.2|)) R :=
    continuousOn_const.add ((continuousOn_const.div continuous_snd.abs.continuousOn
      (fun p hp => (ht0 p hp).ne')).log (fun p hp => (one_div_pos.mpr (ht0 p hp)).ne'))
  have hf (d m : ℝ) : ContinuousOn (f d m) R :=
    ((hJ.mul (continuous_fst.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (hs0 p hp).ne'))).mul
        (hV.rpow_const (fun p hp => Or.inl (Real.rpow_pos_of_pos (ht0 p hp) _).ne'))).mul hlog
  have hP : ContinuousOn (fun p => j p.2 * |k p * g p * h p|) R :=
    hJ.mul (((hk.mul hg).mul hh).abs)
  have hbound : (∫ p, j p.2 * |k p * g p * h p| ∂μ) ≤
      A * B * F * ε * ((∫ p, f (-(3 / 2)) ((n : ℝ) - 1) p ∂μ) +
        ∫ p, f (c ^ 2) 0 p ∂μ) := by
    rw [← integral_add ((hf _ _).integrableOn_compact hRc) ((hf _ _).integrableOn_compact hRc),
      ← integral_const_mul]
    apply integral_mono_ae (hP.integrableOn_compact hRc)
      ((((hf _ _).add (hf _ _)).const_mul _).integrableOn_compact hRc)
    filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
    obtain ⟨hp1, hpk, hpg, hph⟩ := hpoint p hp
    have hell : 0 ≤ 1 + Real.log (1 / |p.2|) := by
      have hh := Real.log_nonneg ((le_div_iff₀ (ht0 p hp)).mpr (by simpa using hp1))
      linarith only [hh]
    have hh := o2Mj_logProfileProduct (hs0 p hp) (Real.rpow_nonneg (abs_nonneg _) _)
      hA hB hF hε0 hell hpk hpg hph
    have hmul := mul_le_mul_of_nonneg_left hh (show 0 ≤ j p.2 by dsimp [j]; positivity)
    convert hmul using 1 <;> (try simp only [Pi.add_apply, f, Real.rpow_zero, mul_one]) <;> ring
  change (∫ p in R, _ ∂(volume.prod volume)) ≤
    A * B * F * ε * ((∫ p in R, _ ∂(volume.prod volume)) +
      ∫ p in R, _ ∂(volume.prod volume)) at hbound
  rw [o2Mj_characteristicIntegral hqe hΛ ha hv _ hP,
    o2Mj_characteristicIntegral hqe hΛ ha hv _ (hf _ _),
    o2Mj_characteristicIntegral hqe hΛ ha hv _ (hf _ _)] at hbound
  have hm1' := hm1 ε hε a v ha haε hv hstart hterminal
  have hm2' := hm2 ε hε a v ha haε hv hstart hterminal
  rw [he1] at hm1'
  have hpow : |a| ^ (c ^ 2 + β * (0 + 1 / 2) + 1) ≤ |a| ^ e :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha.ne)
      (by rw [abs_of_neg ha]; linarith only [ha1]) he2
  have hsum : (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, f (-(3 / 2)) ((n : ℝ) - 1) (s, t)) +
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, f (c ^ 2) 0 (s, t)) ≤
        (C1 + C2) * |a| ^ e := by
    have hh := add_le_add hm1' (hm2'.trans (mul_le_mul_of_nonneg_left hpow hC2.le))
    convert hh using 1 <;> ring
  have hres := hbound.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  convert hres using 1 <;> ring

/-- Graph node O2-MJ (RR-O2 §4.4): the T1 estimate obtained by
half-power logarithmic absorption retains the reviewed spare gain above
kappa-star, uniformly for every integer n>=4. -/
theorem o2Mj_firstEnergyMargin
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    let β := 2 - c ^ 2 * (c ^ 2 + 1)
    97 / 128 ≤ (c ^ 2 + 1 - β) / 2 ∧
      β / 2 + β / 4 ≤ (c ^ 2 + 1 - β) / 2 := by
  intro β
  have hq := o2J2_positiveGap n hn c hc
  have hα := (o2Mj_thirdEnergyExponent n hn c hc).2
  have hβ : β ≤ 23 / 64 := by dsimp [β]; linarith only [hα]
  constructor <;> linarith [hq.1]

end CriticalCollapse.O2Chain
