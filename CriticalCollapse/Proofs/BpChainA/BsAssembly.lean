module

public import CriticalCollapse.Proofs.BpChainA.BsSolution

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-BS, intrinsic strip
assembly: all six source clauses follow from the normalized C3 solution
and the incoming mass lower bound. This helper is instantiated from full
model predecessors in the source-interface module. -/
theorem bs_normalized_strip {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hout : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0)) :
    let D := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := renormLapse D Ω2 r
    let b := stripB (-Λ) u0 D Ω2 r
    let s := stripS (-Λ) u0 D Ω2 r
    (∀ q ∈ D, 1 ≤ hawkingMass Λ D Ω2 r q ∧ hawkingMass Λ D Ω2 r q ≤ 1 + (-Λ) * r q ^ 2) ∧
    (∀ u ∈ Ico u0 0, 8 / ((-Λ) * u ^ 2) ≤ gamma (u, 0)) ∧
    (∀ q ∈ D, partialV D r q = (1 / 2) * Real.exp (-b q)) ∧
    (AntitoneOn (fun u => Ω2 (u, 0)) (Ico u0 0) ∧
      ∀ u ∈ Ico u0 0, Real.exp (-b (u, 0)) * gamma (u, 0) = 2 * Ω2 (u, 0) ∧
        Real.exp (-b (u, 0)) * gamma (u, 0) ≤ 2 * Ω2 (u0, 0)) ∧
    ((∀ u ∈ Ico u0 0, 2 * Real.log (u0 / u) ≤ b (u, 0)) ∧
      Tendsto (fun u => b (u, 0)) (𝓝[<] 0) atTop ∧
      ∀ u ∈ Ico u0 0, Real.exp (-b (u, 0)) ≤ (u / u0) ^ 2) ∧
    ((∀ u ∈ Ico u0 0, s u ≤ (|u0| / 4) * b (u, 0)) ∧
      MonotoneOn s (Ico u0 0) ∧ MonotoneOn (fun u => b (u, 0)) (Ico u0 0) ∧
      ∀ u ∈ Ico u0 0,
        (∫ t in u0..u, |t| * gamma (t, 0) * Real.exp (b (t, 0))) =
          (4 / (-Λ)) * (Real.exp (b (u, 0)) - 1)) := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  let gamma := renormLapse D Ω2 r
  let b := stripB (-Λ) u0 D Ω2 r
  let s := stripS (-Λ) u0 D Ω2 r
  have hgeometry := bs_strip_geometry hΛ hu0 hv1 hs hreg hin hm0
  have htransport := bs_radius_transport hu0 hv1 hs hreg hout
  have hlapse := bs_incoming_lapse hu0 hv1 hs hreg hin hout
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdvc := (DoubleNull.contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn
  have hgammac : ContinuousOn gamma D :=
    hs.2.2.1.continuousOn.div hdvc (fun p hp => (hreg p hp).ne')
  have hline : ∀ u ∈ Ico u0 0, (u, (0 : ℝ)) ∈ D := fun u hu => ⟨hu, le_rfl, hv1.le⟩
  have hgc : ContinuousOn (fun u => gamma (u, 0)) (Ico u0 0) :=
    hgammac.comp (continuous_id.prodMk continuous_const).continuousOn hline
  have hgpos : ∀ u ∈ Ico u0 0, 0 < gamma (u, 0) :=
    fun u hu => div_pos (hs.2.2.2.2.2.1 _ (hline u hu)) (hreg _ (hline u hu))
  have hnorm := fun u hu => bs_cone_integrals (L := -Λ) (Ω2 := Ω2) (v1 := v1) hin (u := u) hu
  have hglower := bs_incoming_gamma hΛ hv1.le hs hreg hin hm0
  have hblower : ∀ u ∈ Ico u0 0, 2 * Real.log (u0 / u) ≤ b (u, 0) := by
    intro u hu
    dsimp only [b, D]
    rw [(hnorm u hu).1]
    exact bs_b_lower (neg_pos.mpr hΛ) hu hgc hglower
  have hmon := bs_monotone (neg_pos.mpr hΛ).le hgc (fun u hu => (hgpos u hu).le)
  refine ⟨?_, hglower, htransport, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨(hgeometry q hq).2.2.2.1, (hgeometry q hq).2.2.2.2.le⟩
  · refine ⟨hlapse.1, ?_⟩
    intro u hu
    exact ⟨(hlapse.2 u hu).1, (hlapse.2 u hu).1.trans_le (hlapse.2 u hu).2⟩
  · exact ⟨hblower, bs_b_tendsto hu0 hblower, fun u hu => bs_exp_decay hu0 hu.2 (hblower u hu)⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [(hnorm u hu).1, (hnorm u hu).2]
      exact bs_s_le_b (neg_pos.mpr hΛ).le hu hgc (fun u hu => (hgpos u hu).le)
    · intro u hu v hv huv
      rw [(hnorm u hu).2, (hnorm v hv).2]
      exact hmon.2 hu hv huv
    · intro u hu v hv huv
      dsimp only
      rw [(hnorm u hu).1, (hnorm v hv).1]
      exact hmon.1 hu hv huv
    · intro u hu
      have hcongr : (∫ t in u0..u, |t| * gamma (t, 0) * Real.exp (b (t, 0))) =
          ∫ t in u0..u, |t| * gamma (t, 0) * Real.exp (coneB (-Λ) u0 (fun t => gamma (t, 0)) t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hu.1] at ht
        dsimp only [b, D, gamma]
        rw [(hnorm t ⟨ht.1, ht.2.trans_lt hu.2⟩).1]
      rw [hcongr, (hnorm u hu).1]
      exact bs_weighted_exp_integral (neg_ne_zero.mpr hΛ.ne) hu hgc

end CriticalCollapse.BpChainA
