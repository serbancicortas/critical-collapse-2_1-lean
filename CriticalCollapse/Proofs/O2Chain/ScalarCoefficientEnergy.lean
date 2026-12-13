module

public import CriticalCollapse.Proofs.O2Chain.LogMoment
public import CriticalCollapse.Proofs.O2Chain.ChartProducts

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-MJ (RR-O2 §4.3, T1): apply the logarithmic product
estimate to the actual background scalar derivatives and exact source chart
coefficient. Coefficient bounds, continuity and integrability are derived
internally; only the source pointwise scalar profiles and domain geometry
are supplied. These clause inputs are not labelled as full predecessors. -/
theorem o2Mj_firstEnergy_source
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ a v B F : ℝ,
      -1 ≤ a → a < 0 → a ≤ Elem.uEps ε → v < 0 →
      vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) → 0 ≤ B → 0 ≤ F →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      characteristicRegion ((1 - ε) * c) Λ a v ⊆ D →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v,
        |p.2| ≤ 1 ∧ |partialU D φ p| ≤ B / |p.1| ∧
        |chartVPartial n (c ^ 2) D φ p| ≤
          F * ((|p.2| ^ (1 / (2 * (n : ℝ)))) ^ ((n : ℝ) - 1) *
            |p.1| ^ (-(1 / 2 : ℝ)) + |p.1| ^ (c ^ 2 + 1))) →
      let ne := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
      let lam := fun t : ℝ => (n : ℝ) / ne *
        Real.exp (-(ε * (2 - ε) * c ^ 2 * Real.log (1 / |t|)))
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) *
            |(lam t * (1 - ε) ^ 2 - 1) * partialU D φ (s, t) *
              chartVPartial n (c ^ 2) D φ (s, t)|) ≤
        C * B * F * ε *
          |a| ^ ((c ^ 2 + 1 - (2 - c ^ 2 * (c ^ 2 + 1))) / 2) := by
  obtain ⟨C, hC, hproduct⟩ := o2Mj_firstEnergy_power n hn c Λ hΛ hc
  refine ⟨C * (4 * (n : ℝ) + 4), mul_pos hC (by positivity), ?_⟩
  intro ε hε a v B F ha1 ha haε hv hstart hterminal hB hF D Ω2 r φ hSol hsub hpoint ne lam
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  let R := characteristicRegion ((1 - ε) * c) Λ a v
  let k := fun p : ℝ × ℝ => lam p.2 * (1 - ε) ^ 2 - 1
  have ht0 (p : ℝ × ℝ) (hp : p ∈ R) : 0 < |p.2| :=
    abs_pos.mpr (hp.2.2.2.trans_lt hv).ne
  have hlog : ContinuousOn (fun p : ℝ × ℝ => Real.log (1 / |p.2|)) R :=
    (continuousOn_const.div continuous_snd.abs.continuousOn
      (fun p hp => (ht0 p hp).ne')).log (fun p hp => (one_div_pos.mpr (ht0 p hp)).ne')
  have hk : ContinuousOn k R :=
    (((Real.continuous_exp.comp_continuousOn
      ((hlog.const_mul (ε * (2 - ε) * c ^ 2)).neg)).const_mul ((n : ℝ) / ne)).mul_const
      ((1 - ε) ^ 2)).sub continuousOn_const
  have hdu : ContinuousOn (partialU D φ) R :=
    (contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub
  have hdv : ContinuousOn (partialV D φ) R :=
    (contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub
  have hV : ContinuousOn (chartVPartial n (c ^ 2) D φ) R :=
    ((continuous_snd.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (ht0 p hp).ne')).const_mul (2 * (n : ℝ))).mul hdv
  have hresult := hproduct ε hε a v (4 * (n : ℝ) + 4) B F ha1 ha haε hv hstart hterminal
    (by positivity) hB hF k (partialU D φ) (chartVPartial n (c ^ 2) D φ) hk hdu hV
      (by
        intro p hp
        obtain ⟨hp1, hpu, hpV⟩ := hpoint p hp
        have hcoeff := o2Mj_chartCoefficient n hn c ε p.2 hc hε.1.le
          (by linarith [hε.2]) (hp.2.2.2.trans_lt hv) hp1
        exact ⟨hp1, hcoeff.2.2, hpu, hpV⟩)
  convert hresult using 1 <;> ring

end CriticalCollapse.O2Chain
