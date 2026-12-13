module

public import CriticalCollapse.Proofs.BpChainA.BackgroundRegion
public import CriticalCollapse.Proofs.BpChainA.Gauge
public import CriticalCollapse.Proofs.Tscp231.Contrapositive

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology Bpx292 BpTsc

/-- Graph node BP-BG#eta-le-delta: apply the
landed finite-cone contrapositive on the complete regular background strip.
Both open inputs are retained with every clause, including the initial
values and the entire three-stage delta bound. The zero-width case is
proved separately. The conclusion is in the actual common bar gauge. -/
theorem bpBg_eta_le_delta_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (B0_ALLMAX : ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ R φ₀ D Ω2 r φ →
      D = D₀ ∧ EqOn Ω2 Ω0 D₀ ∧ EqOn r r0 D₀ ∧ EqOn φ φ0Dev D₀)
    (B0_NOTRAP : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (BP_CONE : ((∀ u ∈ Ico 0 vStar, 0 < r0 (u, vStar) ∧ r0 (u, vStar) ≤ (vStar - u) / 2) ∧
      Tendsto (fun u => r0 (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
    (∀ u ∈ Ico 0 vStar, partialU D₀ r0 (u, vStar) < 0 ∧ 0 < partialV D₀ r0 (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D₀ Ω0 r0 (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, hawkingMass Λ D₀ Ω0 r0 (u, vStar) < 1 + (-Λ) * r0 (u, vStar)^2))

    (vGamma : ℝ) (hvGamma : 0 < vGamma)
    (BP_BG_initial_values_delta :
      (∀ u ∈ Ico (-vStar) 0,
        partialV (barD r0 vStar D₀) (barPull r0 vStar r0) (u, 0) ≤
          Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (u, 0))) ∧
      (∀ v ∈ Icc 0 (bgWidth (-Λ) (barO r0 vStar Ω0 (-vStar, 0)) (-vStar) (2 * R - vStar) vGamma),
        partialV (barD r0 vStar D₀) (barPull r0 vStar r0) (-vStar, v) = 1 / 2 ∧
        barG r0 vStar D₀ Ω0 r0 (-vStar, v) ≤ 2 * barG r0 vStar D₀ Ω0 r0 (-vStar, 0)) ∧
      (∀ q ∈ barBackgroundRegion Λ R vStar vGamma D₀ Ω0 r0,
        bgDelta (barPull r0 vStar r0) q ≤
          200 * Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (q.1, 0)) * q.2 / |q.1| ∧
        200 * Real.exp (-barB Λ r0 vStar D₀ Ω0 r0 (q.1, 0)) * q.2 / |q.1| ≤
          200 * q.2 * |q.1| / vStar ^ 2 ∧
        200 * q.2 * |q.1| / vStar ^ 2 ≤ 1 / 10)) :
    ∀ q ∈ barBackgroundRegion Λ R vStar vGamma D₀ Ω0 r0,
      bgEta (-Λ) (hawkingMass Λ (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0))
        (barPull r0 vStar r0) q ≤ bgDelta (barPull r0 vStar r0) q ∧
      bgDelta (barPull r0 vStar r0) q ≤ 200 * q.2 * |q.1| / vStar ^ 2 := by
  obtain ⟨E, ΩE, rE, φE, hmE, -⟩ :=
    bpExistLam_maximal_of_development ⟨D₀, Ω0, r0, φ0Dev, hd0⟩
  obtain ⟨he, hΩ, hr, hφ⟩ := B0_ALLMAX E ΩE rE φE hmE
  subst E
  have hm0 := Gt21Fix188.isMaximalDevelopment_congr hΩ hr hφ hmE
  obtain ⟨hf, hnorm⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hd0 hD₀Dom
  have hDu : ∀ p ∈ D₀, p.1 < vStar := by intro p hp; rw [hD₀Dom] at hp; exact hp.2
  have hdatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hdatum.symm ▸ hm0
  have hcov := (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 0 hm00 hDu).2
  have hc0 : (0, vStar) ∈ D₀ := by
    rw [hD₀Dom]; exact ⟨⟨by norm_num, hvStar.1.le, hvStar.2.le⟩, hvStar.1⟩
  have hline : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D₀ := by
    intro u hu; rw [hD₀Dom]; exact ⟨⟨hu.1, hu.2.le, hvStar.2.le⟩, hu.2⟩
  have hnorms := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 0 hm00
    (fun u hu => ⟨hline u hu, rfl, rfl, rfl⟩)
  have hwidth := bgWidth_bounds (v1 := 2 * R - vStar) (neg_pos.mpr hΛ) hnorms.2.2 (neg_neg_iff_pos.mpr hvStar.1)
    (by linarith [hvStar.2]) hvGamma
  intro q hq
  have hqu : q.1 ∈ Ico (-vStar) 0 := hq.1
  have hqv : q.2 ∈ Icc 0 (2 * R - vStar) := ⟨hq.2.1.1, hq.2.1.2.trans hwidth.2.2.1⟩
  have hu := hf.mapsTo_inv hqu
  let u := incomingInverse r0 vStar q.1
  have humem : u ∈ Ico 0 vStar := hu
  have hstrip : Ico u vStar ×ˢ Icc vStar (q.2 + vStar) ⊆ D₀ := by
    rintro p ⟨hpu, hpv⟩
    rw [hD₀Dom]
    exact ⟨⟨humem.1.trans hpu.1, hpu.2.le.trans hpv.1, by linarith [hpv.2, hqv.2]⟩, hpu.2⟩
  have hp : (u, q.2 + vStar) ∈ D₀ := hstrip ⟨⟨le_rfl, humem.2⟩, by linarith [hqv.1], le_rfl⟩
  have hmap : barMap r0 vStar (u, q.2 + vStar) = q := by
    apply Prod.ext
    · exact hf.rightInvOn hqu
    · change q.2 + vStar - vStar = q.2; ring
  have hmap0 : barMap r0 vStar (u, vStar) = (q.1, 0) := by
    apply Prod.ext
    · exact hf.rightInvOn hqu
    · simp [barMap]
  have hpull : barPull r0 vStar r0 q = r0 (u, q.2 + vStar) := rfl
  have hpull0 : barPull r0 vStar r0 (q.1, 0) = r0 (u, vStar) := by simp only [barPull, zero_add]; rfl
  have hdelta : bgDelta (barPull r0 vStar r0) q = relativeWidth r0 u vStar (q.2 + vStar) := by
    simp only [bgDelta, hpull, hpull0, relativeWidth]
  have heta : bgEta (-Λ) (hawkingMass Λ (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0))
      (barPull r0 vStar r0) q = eta Λ D₀ Ω0 r0 vStar (q.2 + vStar) u := by
    have hM := (hcov _ hp (by linarith [hqv.1])).1
    have hM0 := (hcov _ (hline u humem) le_rfl).1
    rw [hmap] at hM
    rw [hmap0] at hM0
    simp only [bgEta, eta, massDifference, hpull, hM, hM0, abs_of_neg hΛ]
  have hδbound := BP_BG_initial_values_delta.2.2 q hq
  refine ⟨?_, hδbound.1.trans hδbound.2.1⟩
  rw [hdelta, heta]
  by_cases hv : q.2 = 0
  · simp [hv, eta, massDifference, relativeWidth, (BP_CONE.1.1 u humem).1.ne']
  have hvpos : 0 < q.2 := lt_of_le_of_ne hqv.1 (Ne.symm hv)
  have hrreg : ContDiffOn ℝ 1 r0 D₀ := hd0.2.2.2.2.2.1.2.2.2.1.of_le (by norm_num)
  have hseg : ∀ v ∈ Icc vStar (q.2 + vStar), (u, v) ∈ D₀ :=
    fun v hv => hstrip ⟨⟨le_rfl, humem.2⟩, hv⟩
  have hint := Energy2.integral_partialV_segment hd0.2.2.2.2.2.1.2.1 hrreg
    (a := vStar) (b := q.2 + vStar) (u := u)
    (by simpa only [uIcc_of_le (by linarith : vStar ≤ q.2 + vStar)] using hseg)
  have hcont := (BpTsc.dvRadius_regular hd0).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn
    (show ∀ v ∈ uIcc vStar (q.2 + vStar), (u, v) ∈ D₀ by
      simpa only [uIcc_of_le (by linarith : vStar ≤ q.2 + vStar)] using hseg)
  have hradlt : r0 (u, vStar) < r0 (u, q.2 + vStar) := by
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable
      (fun v hv => B0_NOTRAP _ (hseg v ⟨hv.1.le, hv.2.le⟩)) (by linarith : vStar < q.2 + vStar)
    change 0 < ∫ v in vStar..(q.2 + vStar), partialV D₀ r0 (u, v) at hpos
    rw [hint] at hpos
    linarith
  have hδpos : 0 < relativeWidth r0 u vStar (q.2 + vStar) := by
    unfold relativeWidth
    have hh : (1 : ℝ) < r0 (u, q.2 + vStar) / r0 (u, vStar) := (lt_div_iff₀ (BP_CONE.1.1 u humem).1).mpr (by simpa using hradlt)
    linarith
  have hδsmall : relativeWidth r0 u vStar (q.2 + vStar) ≤ 1 / 10 := by
    rw [← hdelta]
    exact (hδbound.1.trans hδbound.2.1).trans hδbound.2.2
  exact Tscp231.bpTscp hm0 hΛ humem.2 le_rfl (by linarith) (by linarith [hqv.2])
    (fun t ht => hline t ⟨humem.1.trans ht.1, ht.2⟩) hp BP_CONE.1.2
    (fun t ht => BP_CONE.2.2.1 t ⟨humem.1.trans ht.1, ht.2⟩)
    (fun v hv => B0_NOTRAP _ (hseg v hv)) hstrip
    (fun p hp => B0_NOTRAP p (hstrip hp)) ⟨hδpos, hδsmall⟩

end CriticalCollapse.BpChainA
