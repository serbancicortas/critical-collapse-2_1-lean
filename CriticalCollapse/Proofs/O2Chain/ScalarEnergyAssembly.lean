module

public import CriticalCollapse.Proofs.O2Chain.MixedEnergyPower
public import CriticalCollapse.Proofs.O2Chain.ScalarCoefficientEnergy
public import CriticalCollapse.Proofs.O2Chain.ScalarTriangle

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-MJ (RR-O2 §4.3--4.4): the entire actual scalar
product difference on a characteristic region satisfies the reviewed spare
power estimate. The exact chart conversion, T1--T4 decomposition,
integrability and all exponent comparisons are proved internally.
The hypotheses are explicitly source energy/profile clauses, not named
complete predecessor conclusions or an export of the full O2-MJ node. -/
theorem o2Mj_scalarEnergy_source
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v M1 M2 B F η : ℝ,
      -1 ≤ a → a < 0 → a ≤ Elem.uEps ε → v < 0 →
      vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) →
      0 ≤ M1 → 0 ≤ M2 → 0 ≤ B → 0 ≤ F →
      η ≤ (2 - c ^ 2 * (c ^ 2 + 1)) / 40 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D Ω2 r φ → IsDoubleNullSolution 2 Λ D Ω2e re φe →
      characteristicRegion ((1 - ε) * c) Λ a v ⊆ D →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v,
        |p.2| ≤ 1 ∧ |partialU D φ p| ≤ B / |p.1| ∧
        |chartVPartial n (c ^ 2) D φ p| ≤
          F * ((|p.2| ^ (1 / (2 * (n : ℝ)))) ^ ((n : ℝ) - 1) *
            |p.1| ^ (-(1 / 2 : ℝ)) + |p.1| ^ (c ^ 2 + 1))) →
      let ne := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
      let δV := fun p => chartVPartial ne (((1 - ε) * c) ^ 2) D φe p -
        (1 - ε) * chartVPartial n (c ^ 2) D φ p
      let δu := fun p => partialU D φe p - (1 - ε) * partialU D φ p
      let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
      let δ2 := (5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
      ((∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t * δV (a, t) ^ 2) +
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
          ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
            j t * δV (s, t) ^ 2 / |s|) ≤
          M1 * ε ^ 2 * |a| ^ (c ^ 2 * (c ^ 2 + 1) + c ^ 2 - 1 - 2 * η)) →
      (∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v,
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ t), |s| ^ (c ^ 2) * δu (s, t) ^ 2) ≤
          M2 * ε ^ 2 * |a| ^ (δ2 - 2 * η)) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          |partialU D φe (s, t) * partialV D φe (s, t) -
            partialU D φ (s, t) * partialV D φ (s, t)|) ≤
        C * (B * F + Real.sqrt M1 * B + Real.sqrt M2 * F +
          Real.sqrt M1 * Real.sqrt M2) * ε *
            |a| ^ (3 * (2 - c ^ 2 * (c ^ 2 + 1)) / 4) := by
  obtain ⟨C1, hC1, hfirst⟩ := o2Mj_firstEnergy_source n hn c Λ hΛ hc
  obtain ⟨C2, hC2, hsecond⟩ := o2Mj_secondEnergy_power n hn c Λ hΛ hc
  obtain ⟨C3, hC3, hthird⟩ := o2Mj_thirdEnergy_power n hn c Λ hΛ hc
  obtain ⟨C4, hC4, hfourth⟩ := o2Mj_fourthEnergy_power n hn c Λ hΛ hc
  let K := 1 + 4 * (n : ℝ)
  let C := C1 + K * C2 + K * C3 + K * C4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε a v M1 M2 B F η ha1 ha haε hv hstart hterminal hM1 hM2 hB hF hη
    D Ω2 r φ Ω2e re φe hSol hSole hsub hpoint ne δV δu j δ2 hB1 hB2
  have hε0 : 0 ≤ ε := hε.1.le
  let R := characteristicRegion ((1 - ε) * c) Λ a v
  let lam := fun t : ℝ => (n : ℝ) / ne *
    Real.exp (-(ε * (2 - ε) * c ^ 2 * Real.log (1 / |t|)))
  let β := 2 - c ^ 2 * (c ^ 2 + 1)
  let e := 3 * β / 4
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hb := o2Mj_characteristicEndpoint hqe hΛ hv
  have ht0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.2| :=
    abs_pos.mpr (hp.2.2.2.trans_lt hv).ne
  have hdu : ContinuousOn (partialU D φ) R :=
    (contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub
  have hdue : ContinuousOn (partialU D φe) R :=
    (contDiffOn_partialU (n := 1) hSole.2.2.2.2.1 hSole.2.1).continuousOn.mono hsub
  have hchart (N q : ℝ) (f : ℝ × ℝ → ℝ) (hf : ContinuousOn (partialV D f) R) :
      ContinuousOn (chartVPartial N q D f) R :=
    ((continuous_snd.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (ht0 p hp).ne')).const_mul (2 * N)).mul hf
  have hV : ContinuousOn (chartVPartial n (c ^ 2) D φ) R :=
    hchart _ _ _ ((contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub)
  have hVe : ContinuousOn (chartVPartial ne (((1 - ε) * c) ^ 2) D φe) R :=
    hchart _ _ _ ((contDiffOn_partialV (n := 1) hSole.2.2.2.2.1 hSole.2.1).continuousOn.mono hsub)
  have hδV : ContinuousOn δV R := hVe.sub (hV.const_mul _)
  have hδu : ContinuousOn δu R := hdue.sub (hdu.const_mul _)
  have hj : ContinuousOn j (Icc (vCurve ((1 - ε) * c) Λ a) v) :=
    (continuousOn_id.abs.rpow_const
      (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).const_mul _
  have hj0 : ∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v, 0 ≤ j t :=
    fun t ht => by dsimp [j]; positivity
  have hlog : ContinuousOn (fun t : ℝ => Real.log (1 / |t|))
      (Icc (vCurve ((1 - ε) * c) Λ a) v) :=
    (continuousOn_const.div continuous_abs.continuousOn
      (fun t ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).log
        (fun t ht => (one_div_pos.mpr (abs_pos.mpr (ht.2.trans_lt hv).ne)).ne')
  have hlam : ContinuousOn lam (Icc (vCurve ((1 - ε) * c) Λ a) v) :=
    (Real.continuous_exp.comp_continuousOn ((hlog.const_mul _).neg)).const_mul _
  have hbound : ∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v, 0 ≤ lam t ∧ lam t ≤ K := by
    intro t ht
    have hne := (o2C2w_logChartRatio n hn c ε hc hε.1.le (by linarith [hε.2])).1
    have hpos : 0 ≤ lam t := by dsimp [lam]; positivity
    by_cases ht1 : |t| ≤ 1
    · have hcoeff := o2Mj_chartCoefficient n hn c ε t hc hε.1.le
        (by linarith [hε.2]) (ht.2.trans_lt hv) ht1
      refine ⟨hcoeff.1, hcoeff.2.1.trans ?_⟩
      dsimp [K]
      nlinarith [(show (0 : ℝ) ≤ n from Nat.cast_nonneg n), hε.2]
    · have hcurve := (o2Mj_curveOrder hqe hΛ ha hv).mp hstart
      have hp : (a, t) ∈ R := ⟨le_rfl, hcurve, ht.1, ht.2⟩
      exact False.elim (ht1 (hpoint (a, t) hp).1)
  have htri := o2Mj_scalarTriangle hqe hΛ ha hv hε.1.le (by linarith [hε.2]) hK
    (partialU D φ) (chartVPartial n (c ^ 2) D φ) δV δu lam j
      hdu hV hδV hδu hlam hj hj0 hbound
  have heq : (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
        |partialU D φe (s, t) * partialV D φe (s, t) -
          partialU D φ (s, t) * partialV D φ (s, t)|) =
      ∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          j t * |(lam t * (1 - ε) ^ 2 - 1) * partialU D φ (s, t) *
            chartVPartial n (c ^ 2) D φ (s, t) + lam t *
              ((1 - ε) * partialU D φ (s, t) * δV (s, t) +
                (1 - ε) * δu (s, t) * chartVPartial n (c ^ 2) D φ (s, t) +
                  δu (s, t) * δV (s, t))| := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    have hd := o2Mj_scalarProductDecomposition n hn c ε hc hε.1.le
      (by linarith [hε.2]) (ht.2.trans_lt hv) (D := D) (φ := φ) (φe := φe) (p := (s, t))
    change partialU D φe (s, t) * partialV D φe (s, t) -
      partialU D φ (s, t) * partialV D φ (s, t) = j t * _ at hd
    rw [hd, abs_mul, abs_of_nonneg (by dsimp [j]; positivity)]
  rw [heq]
  have h1 := hfirst ε hε a v B F ha1 ha haε hv hstart hterminal hB hF
    D Ω2 r φ hSol hsub hpoint
  have h2 := hsecond ε hε a v M1 B η ha haε hv hstart hterminal hM1 hB
    δV (partialU D φ) hδV hdu hB1 (fun p hp => (hpoint p hp).2.1)
  have h3 := hthird ε hε a v M2 F η ha1 ha haε hv hstart hterminal hM2 hF
    δu (chartVPartial n (c ^ 2) D φ) hδu hV hB2 (fun p hp => (hpoint p hp).2.2)
  have h4 := hfourth ε hε a v M1 M2 η ha haε hv hstart hM1 hM2
    δV δu hδV hδu hB1 hB2
  have hpowers (d : ℝ) (hd : e ≤ d) : |a| ^ d ≤ |a| ^ e :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha.ne)
      (by rw [abs_of_neg ha]; linarith only [ha1]) hd
  have he1 : e ≤ (c ^ 2 + 1 - β) / 2 := by
    have hh := (o2Mj_firstEnergyMargin n hn c hc).2
    change β / 2 + β / 4 ≤ _ at hh
    dsimp [e]; linarith only [hh]
  have he2 : e ≤ (c ^ 2 + 1) / 2 - η := by
    have hβ : β ≤ 23 / 64 := by
      have hh := (o2Mj_thirdEnergyExponent n hn c hc).2
      dsimp [β]; linarith only [hh]
    change η ≤ β / 40 at hη
    dsimp [e]
    linarith [hq.1]
  have hmargins := o2Mj_energyMargins n hn c η hc hη
  have he3 : e ≤ 1 + δ2 / 2 - η := by
    have hh := hmargins.2.2.2.1
    change β / 2 + β / 4 ≤ _ at hh
    dsimp [e]; linarith only [hh]
  have he4 : e ≤ 1 + δ2 / 2 - 2 * η := by
    have hh := hmargins.2.2.2.2
    change β / 2 + β / 4 ≤ _ at hh
    dsimp [e]; linarith only [hh]
  have h1' := h1.trans (mul_le_mul_of_nonneg_left (hpowers _ he1)
    (by positivity : 0 ≤ C1 * B * F * ε))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left (hpowers _ he2)
    (by positivity : 0 ≤ C2 * Real.sqrt M1 * B * ε))
  have h3' := h3.trans (mul_le_mul_of_nonneg_left (hpowers _ he3)
    (by positivity : 0 ≤ C3 * Real.sqrt M2 * F * ε))
  have h4' : (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, j t * |δV (s, t) * δu (s, t)|) ≤
        C4 * Real.sqrt M1 * Real.sqrt M2 * ε * |a| ^ e := by
    have hh := h4.trans (mul_le_mul_of_nonneg_left (hpowers _ he4)
      (by positivity : 0 ≤ C4 * Real.sqrt M1 * Real.sqrt M2 * ε ^ 2))
    exact hh.trans (by gcongr; nlinarith [hε.1, hε.2])
  have hsum := htri.trans (add_le_add (add_le_add (add_le_add h1'
    (mul_le_mul_of_nonneg_left h2' hK)) (mul_le_mul_of_nonneg_left h3' hK))
      (mul_le_mul_of_nonneg_left h4' hK))
  have hKC2 := mul_nonneg hK hC2.le
  have hKC3 := mul_nonneg hK hC3.le
  have hKC4 := mul_nonneg hK hC4.le
  have hcoeff1 : C1 ≤ C := by dsimp [C]; linarith only [hKC2, hKC3, hKC4]
  have hcoeff2 : K * C2 ≤ C := by dsimp [C]; linarith only [hC1, hKC3, hKC4]
  have hcoeff3 : K * C3 ≤ C := by dsimp [C]; linarith only [hC1, hKC2, hKC4]
  have hcoeff4 : K * C4 ≤ C := by dsimp [C]; linarith only [hC1, hKC2, hKC3]
  have hs : C1 * (B * F) + (K * C2) * (Real.sqrt M1 * B) +
      (K * C3) * (Real.sqrt M2 * F) + (K * C4) * (Real.sqrt M1 * Real.sqrt M2) ≤
      C * (B * F + Real.sqrt M1 * B + Real.sqrt M2 * F + Real.sqrt M1 * Real.sqrt M2) := by
    calc
      _ ≤ C * (B * F) + C * (Real.sqrt M1 * B) + C * (Real.sqrt M2 * F) +
          C * (Real.sqrt M1 * Real.sqrt M2) := by gcongr
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hε.1.le)
    (Real.rpow_nonneg (abs_nonneg a) e)
  exact hsum.trans (by convert hm using 1 <;> ring)

end CriticalCollapse.O2Chain
