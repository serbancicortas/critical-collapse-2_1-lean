module

public import CriticalCollapse.Proofs.B0x287.GaugeAnalysis
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set Filter Topology MeasureTheory DoubleNull B0x287 Elem

/-- Graph node COV-GAUGE#centre-profile, analytic
substitution lemma: the reciprocal gauge derivative has a proper Lebesgue integral
up to the missing centre endpoint. Integrability is proved from the source bound
f' >= 1, and the inverse endpoint limit is proved from the diffeomorphism. -/
theorem centreProperTime {a b : ℝ} {f fi : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hf : IsIncrDiffeoOn 2 f fi (Ico a 0) (Ico 0 b))
    (hfd : ∀ u ∈ Ico a 0, 1 ≤ derivWithin f (Ico a 0) u) :
    ∀ s ∈ Ico 0 b,
      IntervalIntegrable (fun σ => (derivWithin f (Ico a 0) (fi σ))⁻¹) volume s b ∧
      (∫ σ in s..b, (derivWithin f (Ico a 0) (fi σ))⁻¹) = -fi s := by
  intro s hs
  let g : ℝ → ℝ := fun σ => (derivWithin f (Ico a 0) (fi σ))⁻¹
  have hg : ContinuousOn g (Ico 0 b) := by
    apply ((hf.contDiffOn_derivWithin (k := 1)).continuousOn.comp
      hf.contDiffOn_inv.continuousOn hf.mapsTo_inv).inv₀
    intro σ hσ
    exact (lt_of_lt_of_le zero_lt_one (hfd _ (hf.mapsTo_inv hσ))).ne'
  have hsub : Ioo s b ⊆ Ico 0 b := fun σ hσ => ⟨hs.1.trans hσ.1.le, hσ.2⟩
  have hint : IntegrableOn g (Ioo s b) := by
    apply IntegrableOn.of_bound (measure_Ioo_lt_top) ((hg.mono hsub).aestronglyMeasurable
      measurableSet_Ioo) 1
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
    have hpos : 0 < derivWithin f (Ico a 0) (fi σ) :=
      lt_of_lt_of_le zero_lt_one (hfd _ (hf.mapsTo_inv (hsub hσ)))
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_le_one_of_one_le₀ (hfd _ (hf.mapsTo_inv (hsub hσ)))
  have hint' : IntervalIntegrable g volume s b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mpr hint
  refine ⟨hint', ?_⟩
  have hd : ∀ σ ∈ Ioo s b, HasDerivAt fi (g σ) σ := by
    intro σ hσ
    have h := hf.symm.hasDerivWithinAt (by norm_num) (hsub hσ)
    rw [hf.derivWithin_inv_eq (by norm_num) (hsub hσ)] at h
    exact h.hasDerivAt (Ico_mem_nhds (hs.1.trans_lt hσ.1) hσ.2)
  have hleft : Tendsto fi (𝓝[>] s) (𝓝 (fi s)) := by
    apply (hf.contDiffOn_inv.continuousOn s hs).mono_left
    rw [nhdsWithin]
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht
    exact ⟨hs.1.trans ht.1.le, ht.2⟩
  have hright : Tendsto fi (𝓝[<] b) (𝓝 0) :=
    (gauge_inverse_tendsto ha hb hf).mono_right nhdsWithin_le_nhds
  simpa only [zero_sub] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.2 hd hint' hleft hright

/-- Graph node COV-GAUGE#centre-profile, centre-trace
form: for the explicitly transformed paper fields, the proper time is -u and the
scalar is minus c times its logarithm. These trace inputs still need to be
extracted from the complete background and gauge predecessor exports. -/
theorem covGaugeCentreProfile_of_sourceTraces {n : ℕ} (hn : 4 ≤ n)
    {a b : ℝ} {f fi : ℝ → ℝ} {Ωp φp : ℝ × ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hf : IsIncrDiffeoOn 2 f fi (Ico a 0) (Ico 0 b))
    (hfd : ∀ u ∈ Ico a 0, 1 ≤ derivWithin f (Ico a 0) u)
    (hΩΓ : ∀ u ∈ Ico a 0, Ωp (u, u) = 1)
    (hφΓ : ∀ u ∈ Ico a 0, φp (u, u) = -b0c n * Real.log (-u)) :
    let Ωm := fun p : ℝ × ℝ => Ωp (fi p.1, fi p.2) /
      (derivWithin f (Ico a 0) (fi p.1) * derivWithin f (Ico a 0) (fi p.2))
    let φm := fun p : ℝ × ℝ => φp (fi p.1, fi p.2)
    ∀ s ∈ Ico 0 b,
      let u := fi s
      f u = s ∧
      (∫ σ in s..b, Real.sqrt (Ωm (σ, σ))) = -u ∧
      φm (s, s) = -b0c n * Real.log (-u) ∧
      φm (s, s) = -b0c n * Real.log (∫ σ in s..b, Real.sqrt (Ωm (σ, σ))) ∧
      b0c n ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
  intro Ωm φm s hs u
  have htrace : ∀ σ ∈ Ico 0 b,
      Real.sqrt (Ωm (σ, σ)) = (derivWithin f (Ico a 0) (fi σ))⁻¹ := by
    intro σ hσ
    have hpos : 0 < derivWithin f (Ico a 0) (fi σ) :=
      lt_of_lt_of_le zero_lt_one (hfd _ (hf.mapsTo_inv hσ))
    dsimp only [Ωm, Prod.fst, Prod.snd]
    rw [hΩΓ _ (hf.mapsTo_inv hσ), Real.sqrt_div (by norm_num),
      Real.sqrt_one, Real.sqrt_mul_self hpos.le, one_div]
  have hint : (∫ σ in s..b, Real.sqrt (Ωm (σ, σ))) = -u := by
    rw [intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hs.2.le]
      filter_upwards [show ∀ᵐ σ : ℝ ∂volume, σ ≠ b from
        by simp [ae_iff]] with σ hσb
      intro hσ
      exact htrace σ ⟨hs.1.trans hσ.1.le, lt_of_le_of_ne hσ.2 hσb⟩)]
    exact (centreProperTime ha hb hf hfd s hs).2
  have hphi : φm (s, s) = -b0c n * Real.log (-u) := hφΓ _ (hf.mapsTo_inv hs)
  exact ⟨hf.rightInvOn hs, hint, hphi, by rw [hint]; exact hphi, b0c_sq_eq n hn⟩

end CriticalCollapse.CovRootA
