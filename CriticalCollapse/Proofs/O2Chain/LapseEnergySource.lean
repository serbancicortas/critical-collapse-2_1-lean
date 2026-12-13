module

public import CriticalCollapse.Proofs.O2Chain.LapseProduct

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.3, gamma part): on the actual source
strip, the B3/B4 logarithms and the preliminary background lapse profile
give the complete characteristic gamma-product estimate for two genuine
C2 solutions. Domain ordering, the epsilon-log cap, continuity and the
lapse-product log bound are all derived. A is fixed before the cutoffs;
the input clauses are not presented as complete predecessor hypotheses. -/
theorem o2Mj_lapseEnergy_source
    (n : ℕ) (hn : 4 ≤ n) (c Λ A : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hA : 0 ≤ A) :
    ∃ U > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ a ∈ Ico (-U) 0, ∀ v B : ℝ,
      a ≤ Elem.uEps ε → v < 0 → vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) → 0 ≤ B →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D Ω2 r φ → IsDoubleNullSolution 2 Λ D Ω2e re φe →
      characteristicRegion ((1 - ε) * c) Λ a v ⊆ D →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v,
        0 < partialV D r p ∧ 0 < partialV D re p ∧
        Ω2 p ≤ B * |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) ∧
        |Real.log (Model2.renormLapse D Ω2e re p) -
          Real.log (Model2.renormLapse D Ω2 r p)| ≤
            A * ε * (1 + Real.log (1 / |p.1|)) ∧
        |Real.log (chartVPartial (1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
            (((1 - ε) * c) ^ 2) D re p) - Real.log (chartVPartial n (c ^ 2) D r p)| ≤
              A * ε * (1 + Real.log (1 / |p.1|))) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          |Model2.renormLapse D Ω2e re (s, t) * partialV D re (s, t) -
            Model2.renormLapse D Ω2 r (s, t) * partialV D r (s, t)|) ≤
        C * B * ε * |a| ^ (c ^ 2 + (2 - c ^ 2 * (c ^ 2 + 1)) / 2 + 1) := by
  obtain ⟨U, hU, hgeometry⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨C0, hC0, henergy⟩ := o2Mj_lapseProductEnergy n hn c Λ hΛ hc
  let H := 1 + 5 * (Real.log 4 + |Real.log (|Λ|)|) + 3 * Real.log 2
  let K := 2 * A + 4 * (n : ℝ) + 2
  have hK : 0 < K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by
    have h4 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    dsimp [H]; positivity
  refine ⟨U, hU, C0 * Real.exp (K * H) * K, by positivity, ?_⟩
  intro ε hε a ha v B haε hv hstart hterminal hB D Ω2 r φ Ω2e re φe hSol hSole hsub hpoint
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hb := o2Mj_characteristicEndpoint hqe hΛ hv
  have hactual (p : ℝ × ℝ) (hp : p ∈ characteristicRegion ((1 - ε) * c) Λ a v) :
      p ∈ firstStrip c Λ a ε :=
    ⟨hp.1, hp.2.1.trans_lt hb, hp.2.2.1, hp.2.2.2.trans hterminal⟩
  have hΩ : ContinuousOn Ω2 (characteristicRegion ((1 - ε) * c) Λ a v) :=
    hSol.2.2.1.continuousOn.mono hsub
  have hΩe : ContinuousOn Ω2e (characteristicRegion ((1 - ε) * c) Λ a v) :=
    hSole.2.2.1.continuousOn.mono hsub
  have hi := henergy ε hε a v K B H ha.2 haε hv hstart hterminal hK.le hB hH
    Ω2 Ω2e hΩ hΩe (by
      intro p hp
      obtain ⟨hr, hre, hprofile, hγ, hm⟩ := hpoint p hp
      have hg := hgeometry a ha ε hε p (hactual p hp)
      have hpos := hSol.2.2.2.2.2.1 p (hsub hp)
      have hpose := hSole.2.2.2.2.2.1 p (hsub hp)
      refine ⟨hpos, hpose, hg.2.2.1.trans hg.2.2.2, hprofile, ?_, ?_⟩
      · exact o2C2w_stripLogCap n hn c Λ ε p.2 hΛ hc hε.1 hε.2 hg.2.1
          (hp.2.2.2.trans hterminal)
      · exact o2Mj_lapseLog_from_charts n hn c ε A hc hε.1.le
          (by linarith [hε.2]) hA (hp.2.1.trans_lt hb) hg.2.1 hg.2.2.2 hg.2.2.1
            hpos hpose hr hre hγ hm)
  have heq : (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
        |Model2.renormLapse D Ω2e re (s, t) * partialV D re (s, t) -
          Model2.renormLapse D Ω2 r (s, t) * partialV D r (s, t)|) =
      ∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, |Ω2e (s, t) - Ω2 (s, t)| := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    obtain ⟨hr, hre, _⟩ := hpoint (s, t) ⟨hs.1, hs.2, ht.1, ht.2⟩
    dsimp only
    unfold Model2.renormLapse
    rw [div_mul_cancel₀ _ hre.ne', div_mul_cancel₀ _ hr.ne']
  rw [heq]
  convert hi using 1 <;> ring

end CriticalCollapse.O2Chain
