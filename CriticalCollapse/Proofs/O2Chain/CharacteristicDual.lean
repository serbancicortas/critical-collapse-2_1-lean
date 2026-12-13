module

public import CriticalCollapse.Proofs.O2Chain.CharacteristicMeasure
public import CriticalCollapse.Proofs.O2Chain.ChartEnergy

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3): the terminal matching point on a
negative characteristic is negative, including when the interval degenerates. -/
theorem o2Mj_characteristicEndpoint {c Λ v : ℝ}
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (hv : v < 0) :
    uCurve c Λ v < 0 := by
  rw [Riid288.uCurve_eq hc hΛ]
  exact neg_neg_of_pos (mul_pos
    (Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _))

/-- Graph node O2-MJ (RR-O2 §4.3, T2/T3): every integrable power moment
of the genuine background V Jacobian is integrated exactly in the original
v chart. The moment m is the power of |V|, with V=-|v|^(1/(2n)). -/
theorem o2Mj_chartMoment (n : ℕ) (hn : 0 < n) {a b m : ℝ}
    (hab : a ≤ b) (hb : b < 0) (hm : -1 < m) :
    (∫ t in Icc a b, (1 / (2 * (n : ℝ))) *
      |t| ^ (1 / (2 * (n : ℝ)) - 1) *
      (|t| ^ (1 / (2 * (n : ℝ)))) ^ m) =
      ((|a| ^ (1 / (2 * (n : ℝ)))) ^ (m + 1) -
        (|b| ^ (1 / (2 * (n : ℝ)))) ^ (m + 1)) / (m + 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : 0 < m + 1 := by linarith only [hm]
  have hβ : 0 < (m + 1) / (2 * (n : ℝ)) := by positivity
  have heq : (∫ t in Icc a b, (1 / (2 * (n : ℝ))) *
      |t| ^ (1 / (2 * (n : ℝ)) - 1) *
      (|t| ^ (1 / (2 * (n : ℝ)))) ^ m) =
      (1 / (2 * (n : ℝ))) *
        ∫ t in Icc a b, |t| ^ ((m + 1) / (2 * (n : ℝ)) - 1) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht0 : 0 < |t| := abs_pos.mpr (ht.2.trans_lt hb).ne
    dsimp only
    rw [← Real.rpow_mul ht0.le, mul_assoc, ← Real.rpow_add ht0]
    congr 2
    ring
  rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    o2J2_powerIntegral hab hb hβ]
  rw [← Real.rpow_mul (abs_nonneg a), ← Real.rpow_mul (abs_nonneg b)]
  have he : (1 / (2 * (n : ℝ))) * (m + 1) = (m + 1) / (2 * (n : ℝ)) := by ring
  rw [he]
  field_simp

/-- Graph node O2-MJ (RR-O2 §4.3, T2/T3): integrate a source monomial
on the actual epsilon-dependent characteristic region. Both the vertical
moment and the horizontal primitive are proved; the only exponent condition
is positivity of the resulting power. The constant precedes epsilon and
both characteristic endpoints. -/
theorem o2Mj_characteristicMoment
    (n : ℕ) (hn : 4 ≤ n) (c Λ d m : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hm : -1 < m)
    (hgain : 0 < d + (2 - c ^ 2 * (c ^ 2 + 1)) * (m + 1) + 1) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v : ℝ,
      a < 0 → a ≤ Elem.uEps ε → v < 0 →
      vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
          |s| ^ d * (|t| ^ (1 / (2 * (n : ℝ)))) ^ m) ≤
        C * |a| ^ (d + (2 - c ^ 2 * (c ^ 2 + 1)) * (m + 1) + 1) := by
  obtain ⟨C0, hC0, hcurve⟩ := o2Mj_curveChartMass n hn c Λ hΛ hc
  let β := 2 - c ^ 2 * (c ^ 2 + 1)
  let gain := d + β * (m + 1) + 1
  let K := C0 ^ (m + 1) / (m + 1)
  have hm1 : 0 < m + 1 := by linarith only [hm]
  have hK : 0 < K := div_pos (Real.rpow_pos_of_pos hC0 _) (by linarith)
  refine ⟨K / gain, div_pos hK hgain, ?_⟩
  intro ε hε a v ha haε hv hstart hterminal
  have hn0 : 0 < n := by omega
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hb := o2Mj_characteristicEndpoint hqe hΛ hv
  have hab := (o2Mj_curveOrder hqe hΛ ha hv).mp hstart
  have hbε : uCurve ((1 - ε) * c) Λ v ≤ Elem.uEps ε := by
    apply ((o2Mj_curveMonotone hqe hΛ).le_iff_le hb.le (Elem.uEps_neg hε.1).le).mp
    simpa only [Riid288.vCurve_uCurve hqe hΛ hv] using hterminal
  have hslice (s : ℝ) (hs : s ∈ Icc a (uCurve ((1 - ε) * c) Λ v))
      (hsε : s ≤ Elem.uEps ε) :
      (∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
          |s| ^ d * (|t| ^ (1 / (2 * (n : ℝ)))) ^ m) ≤
        K * |s| ^ (gain - 1) := by
    have hs0 : s < 0 := hs.2.trans_lt hb
    have hsabs : 0 < |s| := abs_pos.mpr hs0.ne
    have hsv := (o2Mj_curveOrder hqe hΛ hs0 hv).mpr hs.2
    have hmoment := o2Mj_chartMoment n hn0 hsv hv hm
    have hmass := hcurve ε hε s hs0 hsε
    have hp : (|vCurve ((1 - ε) * c) Λ s| ^ (1 / (2 * (n : ℝ)))) ^ (m + 1) ≤
        (C0 * |s| ^ β) ^ (m + 1) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hmass (by linarith)
    calc
      _ = |s| ^ d * ((∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
        (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
          (|t| ^ (1 / (2 * (n : ℝ)))) ^ m)) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        ring
      _ ≤ |s| ^ d * ((C0 * |s| ^ β) ^ (m + 1) / (m + 1)) := by
        rw [hmoment]
        gcongr
        exact (sub_le_self _ (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _)).trans hp
      _ = K * |s| ^ (gain - 1) := by
        rw [Real.mul_rpow hC0.le (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (abs_nonneg _)]
        dsimp [K, gain]
        rw [show d + β * (m + 1) + 1 - 1 = d + β * (m + 1) by ring,
          Real.rpow_add hsabs]
        ring
  have htrunc : (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
          |s| ^ d * (|t| ^ (1 / (2 * (n : ℝ)))) ^ m) ≤
      ∫ s in Icc a (uCurve ((1 - ε) * c) Λ v), K * |s| ^ (gain - 1) := by
    apply integral_mono_of_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact integral_nonneg (fun t => by positivity)
    · exact ((continuousOn_id.abs.rpow_const
        (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt hb).ne).ne')).const_mul K).integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact hslice s hs (hs.2.trans hbε)
  calc
    _ ≤ ∫ s in Icc a (uCurve ((1 - ε) * c) Λ v), K * |s| ^ (gain - 1) := htrunc
    _ = K * ((|a| ^ gain - |uCurve ((1 - ε) * c) Λ v| ^ gain) / gain) := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab, o2J2_powerIntegral hab hb hgain]
    _ ≤ K / gain * |a| ^ gain := by
      have hnon : 0 ≤ |uCurve ((1 - ε) * c) Λ v| ^ gain := by positivity
      have hh := mul_le_mul_of_nonneg_left (sub_le_self (|a| ^ gain) hnon)
        (div_nonneg hK.le hgain.le)
      convert hh using 1 <;> ring

end CriticalCollapse.O2Chain
