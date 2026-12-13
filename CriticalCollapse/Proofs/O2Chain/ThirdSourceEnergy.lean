module

public import CriticalCollapse.Proofs.O2Chain.LapseEnergySource
public import CriticalCollapse.Proofs.O2Chain.ScalarEnergyAssembly

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-MJ (RR-O2 §2, J3, and §4.3--4.4): the entire
printed J3 source difference has the reviewed spare positive power on
the genuine characteristic region. It includes both the gamma product
and all four scalar energy terms. Every integrability and source-product
identity is derived for actual C2 solutions. These are source clauses;
the theorem is not a substitute for complete predecessor conclusions. -/
theorem o2Mj_thirdSourceEnergy
    (n : ℕ) (hn : 4 ≤ n) (c Λ A : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hA : 0 ≤ A) :
    ∃ U > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ a ∈ Ico (-U) 0, ∀ v M1 M2 B η : ℝ,
      a ≤ Elem.uEps ε → v < 0 → vCurve ((1 - ε) * c) Λ a ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) →
      0 ≤ M1 → 0 ≤ M2 → 0 ≤ B → η ≤ (2 - c ^ 2 * (c ^ 2 + 1)) / 40 →
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D Ω2 r φ → IsDoubleNullSolution 2 Λ D Ω2e re φe →
      characteristicRegion ((1 - ε) * c) Λ a v ⊆ D →
      (∀ p ∈ characteristicRegion ((1 - ε) * c) Λ a v,
        0 < partialV D r p ∧ 0 < partialV D re p ∧
        Ω2 p ≤ B * |p.1| ^ (c ^ 2) * |p.2| ^ (-(c ^ 2)) ∧
        |partialU D φ p| ≤ B / |p.1| ∧
        |chartVPartial n (c ^ 2) D φ p| ≤
          B * ((|p.2| ^ (1 / (2 * (n : ℝ)))) ^ ((n : ℝ) - 1) *
            |p.1| ^ (-(1 / 2 : ℝ)) + |p.1| ^ (c ^ 2 + 1)) ∧
        |Real.log (Model2.renormLapse D Ω2e re p) -
          Real.log (Model2.renormLapse D Ω2 r p)| ≤ A * ε * (1 + Real.log (1 / |p.1|)) ∧
        |Real.log (chartVPartial (1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
            (((1 - ε) * c) ^ 2) D re p) - Real.log (chartVPartial n (c ^ 2) D r p)| ≤
              A * ε * (1 + Real.log (1 / |p.1|))) →
      let ne := 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
      let δV := fun p => chartVPartial ne (((1 - ε) * c) ^ 2) D φe p -
        (1 - ε) * chartVPartial n (c ^ 2) D φ p
      let δu := fun p => partialU D φe p - (1 - ε) * partialU D φ p
      let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
      let δ2 := (5 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)
      ((∫ t in Icc (vCurve ((1 - ε) * c) Λ a) v, j t * δV (a, t) ^ 2) +
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
          ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, j t * δV (s, t) ^ 2 / |s|) ≤
          M1 * ε ^ 2 * |a| ^ (c ^ 2 * (c ^ 2 + 1) + c ^ 2 - 1 - 2 * η)) →
      (∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ a) v,
        (∫ s in Icc a (uCurve ((1 - ε) * c) Λ t), |s| ^ (c ^ 2) * δu (s, t) ^ 2) ≤
          M2 * ε ^ 2 * |a| ^ (δ2 - 2 * η)) →
      (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
          |((Λ / 2) * Ω2e (s, t) - partialU D φe (s, t) * partialV D φe (s, t)) -
            ((Λ / 2) * Ω2 (s, t) - partialU D φ (s, t) * partialV D φ (s, t))|) ≤
        C * (B + B ^ 2 + Real.sqrt M1 * B + Real.sqrt M2 * B +
          Real.sqrt M1 * Real.sqrt M2) * ε *
            |a| ^ (3 * (2 - c ^ 2 * (c ^ 2 + 1)) / 4) := by
  obtain ⟨Ug, hUg, Cg, hCg, hgamma⟩ := o2Mj_lapseEnergy_source n hn c Λ A hΛ hc hA
  obtain ⟨Us, hUs, hgeometry⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨Cs, hCs, hscalar⟩ := o2Mj_scalarEnergy_source n hn c Λ hΛ hc
  let U := min (min Ug Us) 1
  let C := |Λ| / 2 * Cg + Cs + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U, lt_min (lt_min hUg hUs) one_pos, C, hC, ?_⟩
  intro ε hε a ha v M1 M2 B η haε hv hstart hterminal hM1 hM2 hB hη
    D Ω2 r φ Ω2e re φe hSol hSole hsub hpoint ne δV δu j δ2 hB1 hB2
  have hε0 : 0 ≤ ε := hε.1.le
  have hUa : U ≤ Ug := (min_le_left _ _).trans (min_le_left _ _)
  have hUsa : U ≤ Us := (min_le_left _ _).trans (min_le_right _ _)
  have haG : a ∈ Ico (-Ug) 0 := ⟨(neg_le_neg hUa).trans ha.1, ha.2⟩
  have haS : a ∈ Ico (-Us) 0 := ⟨(neg_le_neg hUsa).trans ha.1, ha.2⟩
  have ha1 : -1 ≤ a := (neg_le_neg (min_le_right (min Ug Us) 1)).trans ha.1
  have hq := o2J2_positiveGap n hn c hc
  have hqe : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hb := o2Mj_characteristicEndpoint hqe hΛ hv
  let R := characteristicRegion ((1 - ε) * c) Λ a v
  let μ := (volume.prod volume).restrict R
  have hRc := o2Mj_characteristicCompact hqe hΛ ha.2 hv
  have hactual (p : ℝ × ℝ) (hp : p ∈ R) : p ∈ firstStrip c Λ a ε :=
    ⟨hp.1, hp.2.1.trans_lt hb, hp.2.2.1, hp.2.2.2.trans hterminal⟩
  have hg := hgamma ε hε a haG v B haε hv hstart hterminal hB D Ω2 r φ Ω2e re φe
    hSol hSole hsub (by
      intro p hp
      obtain ⟨hr, hre, hΩ, _, _, hγ, hm⟩ := hpoint p hp
      exact ⟨hr, hre, hΩ, hγ, hm⟩)
  have hs := hscalar ε hε a v M1 M2 B B η ha1 ha.2 haε hv hstart hterminal
    hM1 hM2 hB hB hη D Ω2 r φ Ω2e re φe hSol hSole hsub (by
      intro p hp
      have ht := hgeometry a haS ε hε p (hactual p hp)
      exact ⟨ht.2.2.1.trans ht.2.2.2, (hpoint p hp).2.2.2.1, (hpoint p hp).2.2.2.2.1⟩)
      hB1 hB2
  have hΩ : ContinuousOn Ω2 R := hSol.2.2.1.continuousOn.mono hsub
  have hΩe : ContinuousOn Ω2e R := hSole.2.2.1.continuousOn.mono hsub
  have hdu : ContinuousOn (partialU D φ) R :=
    (contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub
  have hdv : ContinuousOn (partialV D φ) R :=
    (contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mono hsub
  have hdue : ContinuousOn (partialU D φe) R :=
    (contDiffOn_partialU (n := 1) hSole.2.2.2.2.1 hSole.2.1).continuousOn.mono hsub
  have hdve : ContinuousOn (partialV D φe) R :=
    (contDiffOn_partialV (n := 1) hSole.2.2.2.2.1 hSole.2.1).continuousOn.mono hsub
  let g := fun p => |Ω2e p - Ω2 p|
  let s := fun p => |partialU D φe p * partialV D φe p - partialU D φ p * partialV D φ p|
  let f := fun p => |((Λ / 2) * Ω2e p - partialU D φe p * partialV D φe p) -
    ((Λ / 2) * Ω2 p - partialU D φ p * partialV D φ p)|
  have hgc : ContinuousOn g R := (hΩe.sub hΩ).abs
  have hsc : ContinuousOn s R := ((hdue.mul hdve).sub (hdu.mul hdv)).abs
  have hfc : ContinuousOn f R :=
    (((hΩe.const_mul _).sub (hdue.mul hdve)).sub ((hΩ.const_mul _).sub (hdu.mul hdv))).abs
  have hgi : (∫ p, g p ∂μ) ≤
      Cg * B * ε * |a| ^ (c ^ 2 + (2 - c ^ 2 * (c ^ 2 + 1)) / 2 + 1) := by
    change (∫ p in R, g p ∂(volume.prod volume)) ≤ _
    rw [o2Mj_characteristicIntegral hqe hΛ ha.2 hv g hgc]
    have heq : (∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
      ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v,
        |Model2.renormLapse D Ω2e re (s, t) * partialV D re (s, t) -
          Model2.renormLapse D Ω2 r (s, t) * partialV D r (s, t)|) =
      ∫ s in Icc a (uCurve ((1 - ε) * c) Λ v),
        ∫ t in Icc (vCurve ((1 - ε) * c) Λ s) v, g (s, t) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      obtain ⟨hr, hre, _⟩ := hpoint (x, t) ⟨hx.1, hx.2, ht.1, ht.2⟩
      dsimp only [g]
      unfold Model2.renormLapse
      rw [div_mul_cancel₀ _ hre.ne', div_mul_cancel₀ _ hr.ne']
    rw [← heq]
    exact hg
  have hsi : (∫ p, s p ∂μ) ≤ Cs *
      (B * B + Real.sqrt M1 * B + Real.sqrt M2 * B + Real.sqrt M1 * Real.sqrt M2) * ε *
        |a| ^ (3 * (2 - c ^ 2 * (c ^ 2 + 1)) / 4) := by
    change (∫ p in R, s p ∂(volume.prod volume)) ≤ _
    rw [o2Mj_characteristicIntegral hqe hΛ ha.2 hv s hsc]
    exact hs
  have hbound : (∫ p, f p ∂μ) ≤ |Λ| / 2 * (∫ p, g p ∂μ) + ∫ p, s p ∂μ := by
    have hi : Integrable (fun p => |Λ| / 2 * g p) μ := (hgc.const_mul _).integrableOn_compact hRc
    have his : Integrable s μ := hsc.integrableOn_compact hRc
    rw [← integral_const_mul, ← integral_add hi his]
    apply integral_mono_ae (hfc.integrableOn_compact hRc) (hi.add his)
    filter_upwards [ae_restrict_mem hRc.measurableSet] with p hp
    have heq : ((Λ / 2) * Ω2e p - partialU D φe p * partialV D φe p) -
      ((Λ / 2) * Ω2 p - partialU D φ p * partialV D φ p) =
        (Λ / 2) * (Ω2e p - Ω2 p) -
          (partialU D φe p * partialV D φe p - partialU D φ p * partialV D φ p) := by ring
    dsimp [f, g, s]
    rw [heq]
    simpa only [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using abs_sub
      ((Λ / 2) * (Ω2e p - Ω2 p)) (partialU D φe p * partialV D φe p - partialU D φ p * partialV D φ p)
  let β := 2 - c ^ 2 * (c ^ 2 + 1)
  let e := 3 * β / 4
  have hexp : e ≤ c ^ 2 + β / 2 + 1 := by
    have hβ : β ≤ 23 / 64 := by
      have hh := (o2Mj_thirdEnergyExponent n hn c hc).2
      dsimp [β]; linarith only [hh]
    dsimp [e]; linarith [hq.1]
  have hp : |a| ^ (c ^ 2 + β / 2 + 1) ≤ |a| ^ e :=
    Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha.2.ne)
      (by rw [abs_of_neg ha.2]; linarith only [ha1]) hexp
  have hg' := hgi.trans (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ Cg * B * ε))
  have hres := hbound.trans (add_le_add (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ |Λ| / 2)) hsi)
  have hcg : |Λ| / 2 * Cg ≤ C := by dsimp [C]; linarith only [hCs]
  have hcs : Cs ≤ C := by
    have hnon : 0 ≤ |Λ| / 2 * Cg := by positivity
    dsimp [C]; linarith only [hnon]
  have hcoeff : (|Λ| / 2 * Cg) * B + Cs *
      (B * B + Real.sqrt M1 * B + Real.sqrt M2 * B + Real.sqrt M1 * Real.sqrt M2) ≤
      C * (B + B ^ 2 + Real.sqrt M1 * B + Real.sqrt M2 * B + Real.sqrt M1 * Real.sqrt M2) := by
    calc
      _ ≤ C * B + C * (B * B + Real.sqrt M1 * B + Real.sqrt M2 * B + Real.sqrt M1 * Real.sqrt M2) := by gcongr
      _ = _ := by ring
  have hh := hres.trans (by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hε0)
      (Real.rpow_nonneg (abs_nonneg a) e)
    convert hm using 1 <;> ring)
  change (∫ p in R, f p ∂(volume.prod volume)) ≤ _ at hh
  rw [o2Mj_characteristicIntegral hqe hΛ ha.2 hv f hfc] at hh
  exact hh

end CriticalCollapse.O2Chain
