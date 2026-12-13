module

public import CriticalCollapse.Proofs.O2Chain.CharacteristicDual

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3, T2): the complementary background
du-phi energy on the actual characteristic region. The source pointwise
bound C/|u| yields the exact gain 2-alpha; no complementary integral bound
or integrability premise is assumed. -/
theorem o2Mj_firstBackgroundEnergy
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v B : ℝ,
      a < 0 → a ≤ Elem.uEps ε → v < 0 →
      vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) → 0 ≤ B →
      ∀ h : ℝ × ℝ → ℝ,
      ContinuousOn h (characteristicRegion ((1 - ε) * c) Λ a v) →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v, |h p| ≤ B / |p.1|) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
          |s| * h (s, t) ^ 2) ≤
        C * B ^ 2 * |a| ^ (2 - c ^ 2 * (c ^ 2 + 1)) := by
  have hq := o2J2_positiveGap n hn c hc
  have hβ : 0 < -1 + (2 - c ^ 2 * (c ^ 2 + 1)) * (0 + 1) + 1 := by
    linarith [hq.2.2]
  obtain ⟨C, hC, hmoment⟩ := o2Mj_characteristicMoment n hn c Λ (-1) 0 hΛ hc (by norm_num) hβ
  refine ⟨C, hC, ?_⟩
  intro ε hε a v B ha haε hv hstart hterminal hB h hh hpoint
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
  have hJ : ContinuousOn (fun p : ℝ × ℝ => j p.2) R :=
    ((continuous_snd.abs.continuousOn).rpow_const
      (fun p hp => Or.inl (ht0 p hp).ne')).const_mul _
  have hS : ContinuousOn (fun p : ℝ × ℝ => |p.1|) R := continuous_fst.abs.continuousOn
  have hD : ContinuousOn (fun p : ℝ × ℝ => j p.2 * |p.1| * h p ^ 2) R :=
    (hJ.mul hS).mul (hh.pow 2)
  have hF : ContinuousOn (fun p : ℝ × ℝ => j p.2 * |p.1| ^ (-1 : ℝ)) R :=
    hJ.mul (hS.rpow_const (fun p hp => Or.inl (hs0 p hp).ne'))
  have hbound : (∫ p, j p.2 * |p.1| * h p ^ 2 ∂μ) ≤
      B ^ 2 * ∫ p, j p.2 * |p.1| ^ (-1 : ℝ) ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hD.integrableOn_compact hRc)
      ((hF.const_mul _).integrableOn_compact hRc)
    filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
    have hsq : h p ^ 2 ≤ (B / |p.1|) ^ 2 := by
      rw [← sq_abs (h p)]
      exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg hB (hs0 p hp).le)).mpr (hpoint p hp)
    calc
      _ ≤ j p.2 * |p.1| * (B / |p.1|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by dsimp [j]; positivity)
      _ = B ^ 2 * (j p.2 * |p.1| ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg_one]
        field_simp [(hs0 p hp).ne']
  have heq := o2Mj_characteristicIntegral hqe hΛ ha hv _ hD
  have hfeq := o2Mj_characteristicIntegral hqe hΛ ha hv _ hF
  change (∫ p in R, j p.2 * |p.1| * h p ^ 2 ∂(volume.prod volume)) ≤
    B ^ 2 * ∫ p in R, j p.2 * |p.1| ^ (-1 : ℝ) ∂(volume.prod volume) at hbound
  rw [heq, hfeq] at hbound
  have hm := hmoment ε hε a v ha haε hv hstart hterminal
  simp only [Real.rpow_zero, mul_one, zero_add, one_mul, neg_add_cancel_left] at hm
  calc
    _ ≤ B ^ 2 * (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, j t * |s| ^ (-1 : ℝ)) := hbound
    _ ≤ B ^ 2 * (C * |a| ^ (2 - c ^ 2 * (c ^ 2 + 1))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
      convert hm using 1 <;> ring
    _ = _ := by ring

/-- Graph node O2-MJ (RR-O2 §4.3, T3): square the two monomials in
the source dV-phi estimate with its exact B2 dual weight. -/
theorem o2Mj_scalarProfileSquare {x y q m B h : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hB : 0 ≤ B)
    (hh : |h| ≤ B * (y ^ m * x ^ (-(1 / 2 : ℝ)) + x ^ (q + 1))) :
    x ^ (-q) * h ^ 2 ≤ 2 * B ^ 2 *
      (x ^ (-q - 1) * y ^ (2 * m) + x ^ (q + 2)) := by
  let A := y ^ m * x ^ (-(1 / 2 : ℝ))
  let D := x ^ (q + 1)
  have hAD : 0 ≤ A + D := by dsimp [A, D]; positivity
  have hsq : h ^ 2 ≤ B ^ 2 * (A + D) ^ 2 := by
    rw [← mul_pow, ← sq_abs h]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB hAD)).mpr hh
  have htwo : h ^ 2 ≤ 2 * B ^ 2 * (A ^ 2 + D ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (A - D))]
  have hA : x ^ (-q) * A ^ 2 = x ^ (-q - 1) * y ^ (2 * m) := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_two (y ^ m), ← Real.rpow_mul hy,
      ← Real.rpow_two (x ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hx.le]
    rw [show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num,
      show m * 2 = 2 * m by ring]
    calc
      _ = (x ^ (-q) * x ^ (-1 : ℝ)) * y ^ (2 * m) := by ring
      _ = _ := by rw [← Real.rpow_add hx]; congr 2 <;> ring
  have hD : x ^ (-q) * D ^ 2 = x ^ (q + 2) := by
    dsimp [D]
    rw [← Real.rpow_two (x ^ (q + 1)), ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    congr 1
    ring
  calc
    _ ≤ x ^ (-q) * (2 * B ^ 2 * (A ^ 2 + D ^ 2)) :=
      mul_le_mul_of_nonneg_left htwo (Real.rpow_nonneg hx.le _)
    _ = 2 * B ^ 2 * (x ^ (-q) * A ^ 2 + x ^ (-q) * D ^ 2) := by ring
    _ = _ := by rw [hA, hD]

/-- Graph node O2-MJ (RR-O2 §4.3, T3): the complete complementary
background dV-phi energy is bounded by C B² |a|^alpha. Both monomials
in the source dV-phi bound are retained, and their characteristic integrals
are evaluated using the actual background chart and perturbed curve. -/
theorem o2Mj_secondBackgroundEnergy
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v B : ℝ,
      -1 ≤ a → a < 0 → a ≤ Elem.uEps ε → v < 0 →
      vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) → 0 ≤ B →
      ∀ h : ℝ × ℝ → ℝ,
      ContinuousOn h (characteristicRegion ((1 - ε) * c) Λ a v) →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v,
        |h p| ≤ B * ((|p.2| ^ (1 / (2 * (n : ℝ)))) ^ ((n : ℝ) - 1) *
          |p.1| ^ (-(1 / 2 : ℝ)) + |p.1| ^ (c ^ 2 + 1))) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
          |s| ^ (-(c ^ 2)) * h (s, t) ^ 2) ≤
        C * B ^ 2 * |a| ^ (c ^ 2 * (c ^ 2 + 1)) := by
  let α := c ^ 2 * (c ^ 2 + 1)
  let β := 2 - α
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := o2J2_positiveGap n hn c hc
  have hα : 0 < α := mul_pos (by linarith [hq.1]) (by positivity)
  have hexp : -c ^ 2 - 1 + β * (2 * (n : ℝ) - 2 + 1) + 1 = α := by
    have h := (o2Mj_thirdEnergyExponent n hn c hc).1
    have hβ : β * (2 * (n : ℝ)) = c ^ 2 + 2 := by
      dsimp [β, α]
      rw [hc]
      field_simp
      <;> ring
    dsimp [β]
    dsimp [β] at hβ
    nlinarith only [hβ]
  have hexp2 : c ^ 2 + 2 + β * (0 + 1) + 1 = c ^ 2 + 5 - α := by dsimp [β]; ring
  have horder : α ≤ c ^ 2 + 5 - α := by
    have hsq : (c ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg c, hq.2.1]
    dsimp [α]
    nlinarith [hq.1, hq.2.1]
  obtain ⟨C1, hC1, hm1⟩ := o2Mj_characteristicMoment n hn c Λ (-c ^ 2 - 1)
    (2 * (n : ℝ) - 2) hΛ hc (by linarith) (by rw [hexp]; exact hα)
  obtain ⟨C2, hC2, hm2⟩ := o2Mj_characteristicMoment n hn c Λ (c ^ 2 + 2) 0
    hΛ hc (by norm_num) (by rw [hexp2]; exact hα.trans_le horder)
  refine ⟨2 * (C1 + C2), by positivity, ?_⟩
  intro ε hε a v B ha1 ha haε hv hstart hterminal hB h hh hpoint
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hb := o2Mj_characteristicEndpoint hqe hΛ hv
  let R := characteristicRegion ((1 - ε) * c) Λ a v
  let μ := (volume.prod volume).restrict R
  let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
  let f1 := fun p : ℝ × ℝ => j p.2 * |p.1| ^ (-c ^ 2 - 1) *
    (|p.2| ^ (1 / (2 * (n : ℝ)))) ^ (2 * (n : ℝ) - 2)
  let f2 := fun p : ℝ × ℝ => j p.2 * |p.1| ^ (c ^ 2 + 2)
  have hRc : IsCompact R := o2Mj_characteristicCompact hqe hΛ ha hv
  have hs0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.1| :=
    abs_pos.mpr (hp.2.1.trans_lt hb).ne
  have ht0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.2| :=
    abs_pos.mpr (hp.2.2.2.trans_lt hv).ne
  have hJ : ContinuousOn (fun p : ℝ × ℝ => j p.2) R :=
    ((continuous_snd.abs.continuousOn).rpow_const
      (fun p hp => Or.inl (ht0 p hp).ne')).const_mul _
  have hSp (d : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1| ^ d) R :=
    continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (hs0 p hp).ne')
  have hV : ContinuousOn (fun p : ℝ × ℝ => |p.2| ^ (1 / (2 * (n : ℝ)))) R :=
    continuous_snd.abs.continuousOn.rpow_const (fun p hp => Or.inl (ht0 p hp).ne')
  have hf1 : ContinuousOn f1 R := (hJ.mul (hSp _)).mul
    (hV.rpow_const (fun p hp => Or.inl (Real.rpow_pos_of_pos (ht0 p hp) _).ne'))
  have hf2 : ContinuousOn f2 R := hJ.mul (hSp _)
  have hD : ContinuousOn (fun p : ℝ × ℝ => j p.2 * |p.1| ^ (-c ^ 2) * h p ^ 2) R :=
    (hJ.mul (hSp _)).mul (hh.pow 2)
  have hbound : (∫ p, j p.2 * |p.1| ^ (-c ^ 2) * h p ^ 2 ∂μ) ≤
      2 * B ^ 2 * ((∫ p, f1 p ∂μ) + ∫ p, f2 p ∂μ) := by
    rw [← integral_add (hf1.integrableOn_compact hRc) (hf2.integrableOn_compact hRc),
      ← integral_const_mul]
    apply integral_mono_ae (hD.integrableOn_compact hRc)
      (((hf1.add hf2).const_mul _).integrableOn_compact hRc)
    filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
    have hs := o2Mj_scalarProfileSquare (hs0 p hp)
      (Real.rpow_nonneg (abs_nonneg _) _) hB (hpoint p hp)
    have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ j p.2 by dsimp [j]; positivity)
    have he : 2 * ((n : ℝ) - 1) = 2 * (n : ℝ) - 2 := by ring
    convert hs' using 1 <;> (try simp only [Pi.add_apply, f1, f2, he]) <;> ring
  have heq := o2Mj_characteristicIntegral hqe hΛ ha hv _ hD
  have heq1 := o2Mj_characteristicIntegral hqe hΛ ha hv _ hf1
  have heq2 := o2Mj_characteristicIntegral hqe hΛ ha hv _ hf2
  change (∫ p in R, _ ∂(volume.prod volume)) ≤
    2 * B ^ 2 * ((∫ p in R, f1 p ∂(volume.prod volume)) +
      ∫ p in R, f2 p ∂(volume.prod volume)) at hbound
  rw [heq, heq1, heq2] at hbound
  have hm1' := hm1 ε hε a v ha haε hv hstart hterminal
  have hm2' := hm2 ε hε a v ha haε hv hstart hterminal
  rw [hexp] at hm1'
  rw [hexp2] at hm2'
  simp only [Real.rpow_zero, mul_one] at hm2'
  have hpower : |a| ^ (c ^ 2 + 5 - α) ≤ |a| ^ α :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha.ne)
      (by rw [abs_of_neg ha]; linarith only [ha1]) horder
  calc
    _ ≤ 2 * B ^ 2 * ((∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, f1 (s, t)) +
      ∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, f2 (s, t)) := hbound
    _ ≤ 2 * B ^ 2 * (C1 * |a| ^ α + C2 * |a| ^ (c ^ 2 + 5 - α)) := by
      gcongr
    _ ≤ 2 * B ^ 2 * (C1 * |a| ^ α + C2 * |a| ^ α) := by gcongr
    _ = _ := by dsimp [α]; ring

end CriticalCollapse.O2Chain
