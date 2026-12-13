module

public import CriticalCollapse.Proofs.BpChainA.ModelContext
public import CriticalCollapse.Proofs.BpChainA.EtaPoint
public import CriticalCollapse.Proofs.BpChainA.LocalGeometry
public import CriticalCollapse.Proofs.BpChainA.LocalImproveA1
public import CriticalCollapse.Proofs.BpChainA.BoxBootstrap

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2 Bpx292

/-- Graph node BP-BG, actual localized bootstrap closure
. The source A1/A2 ratios close on each
compact past box. Every local improvement is derived from the equations
and the regular-background trapped-surface contrapositive. -/
theorem bpBg_bootstrap_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    (hgammaEdge : ∀ v ∈ Icc 0 (min vGamma (2 * R - vStar)),
      renormLapse (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) ((-vStar), v) ≤
        2 * renormLapse (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) ((-vStar), 0))
 :
    let D := barD r0 vStar D₀
    let O := barO r0 vStar Ω0
    let r := barPull r0 vStar r0
    let gamma := renormLapse D O r
    let b := stripB (-Λ) (-vStar) D O r
    ∀ q ∈ barBackgroundRegion Λ R vStar vGamma D₀ Ω0 r0,
      partialV D r q ≤ Real.exp (-b (q.1, 0)) ∧
      gamma q ≤ 2 * gamma (q.1, 0) := by
  obtain ⟨hE, hm, hs, hreg, hin, hout, hm0⟩ :=
    bg_model_context_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE
  let u0 := -vStar
  let v1 := 2 * R - vStar
  let D := Ico u0 0 ×ˢ Icc 0 v1
  let O := barO r0 vStar Ω0
  let r := barPull r0 vStar r0
  let phi := barPull r0 vStar φ0Dev
  let gamma := renormLapse D O r
  let b := stripB (-Λ) u0 D O r
  let s := stripS (-Λ) u0 D O r
  let v0 := bgWidth (-Λ) (O (u0, 0)) u0 v1 vGamma
  let P := backgroundRegion u0 v0 (bgEpsilon (-Λ) (O (u0, 0))) s
  have hu0 : u0 < 0 := neg_neg_iff_pos.mpr hvStar.1
  have hv1 : 0 < v1 := by dsimp [v1]; linarith [hvStar.2]
  have hout' : ∀ v ∈ Icc 0 v1, r (u0, v) = (v - u0) / 2 := by
    simpa only [u0, v1, r, sub_neg_eq_add] using hout
  simp only [hE] at hgammaEdge
  have hBS := bs_normalized_strip hΛ hu0 hv1 hs hreg hin hout' hm0
  have ha0 : 0 < O (u0, 0) := hs.2.2.2.2.2.1 (u0, 0)
    ⟨⟨le_rfl, hu0⟩, le_rfl, hv1.le⟩
  have hwidth := bgWidth_bounds (neg_pos.mpr hΛ) ha0 hu0 hv1 hvGamma
  have hPsub : P ⊆ D := fun q hq =>
    ⟨hq.1, hq.2.1.1, hq.2.1.2.trans hwidth.2.2.1⟩
  have hsmono : MonotoneOn s (Ico u0 0) := hBS.2.2.2.2.2.2.1
  have hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u := by
    intro u hu
    have hz : s u0 = 0 := by simp [s, stripS]
    rw [← hz]
    exact hsmono ⟨le_rfl, hu0⟩ hu hu.1
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hdvc : ContinuousOn (partialV D r) D :=
    (DoubleNull.contDiffOn_partialV (n := 0) hr1 hs.2.1).continuousOn
  have hgc : ContinuousOn gamma D :=
    hs.2.2.1.continuousOn.div hdvc (fun p hp => (hreg p hp).ne')
  have hline : ∀ u ∈ Ico u0 0, (u, (0 : ℝ)) ∈ D :=
    fun u hu => ⟨hu, le_rfl, hv1.le⟩
  have hgp : ∀ p ∈ D, 0 < gamma p :=
    fun p hp => div_pos (hs.2.2.2.2.2.1 _ hp) (hreg _ hp)
  have hexp : ∀ u ∈ Ico u0 0, 2 * partialV D r (u, 0) = Real.exp (-b (u, 0)) := by
    intro u hu
    have hh := hBS.2.2.1 (u, 0) (hline u hu)
    linarith
  let f := fun q : ℝ × ℝ => partialV D r q / (2 * partialV D r (q.1, 0))
  let g := fun q : ℝ × ℝ => gamma q / gamma (q.1, 0)
  have hfc : ContinuousOn f D := hdvc.div
    ((hdvc.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun q hq => hline q.1 hq.1)).const_mul 2)
    (fun q hq => (mul_pos (by norm_num) (hreg _ (hline q.1 hq.1))).ne')
  have hggc : ContinuousOn g D := hgc.div
    (hgc.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun q hq => hline q.1 hq.1))
    (fun q hq => (hgp _ (hline q.1 hq.1)).ne')
  have hη : ∀ q ∈ D, bgDelta r q ≤ 1 / 10 →
      bgEta (-Λ) (hawkingMass Λ D O r) r q ≤ bgDelta r q := by
    intro q hq hsmall
    have hh := bg_eta_at_point_of_inputs hΛ hvStar hd0 hD₀Dom
      B0_ALLMAX B0_NOTRAP BP_CONE hq.1 hq.2 hsmall
    simpa only [hE] using hh
  dsimp only
  unfold barBackgroundRegion Bpx292.barS Bpx292.barG
  simp only [hE]
  change ∀ q ∈ P, partialV D r q ≤ Real.exp (-b (q.1, 0)) ∧
    gamma q ≤ 2 * gamma (q.1, 0)
  intro q hq
  have hrectP : Icc u0 q.1 ×ˢ Icc 0 q.2 ⊆ P := by
    intro p hp
    exact bg_region_past hsmono hs0 hq
      ⟨⟨hp.1.1, hp.1.2.trans_lt hq.1.2⟩, hp.2.1, hp.2.2.trans hq.2.1.2⟩
      ⟨hp.1.2, hp.2.2⟩
  have hrectD := hrectP.trans hPsub
  have hcorner : (u0, (0 : ℝ)) ∈ D := hline u0 ⟨le_rfl, hu0⟩
  have h0 : f (u0, 0) ≤ 100 ∧ g (u0, 0) ≤ 100 := by
    dsimp only [f, g]
    have hd := hreg _ hcorner
    have hg := hgp _ hcorner
    constructor
    · apply (div_le_iff₀ (mul_pos (by norm_num) hd)).mpr
      nlinarith
    · rw [div_self hg.ne']
      norm_num
  have hclose := bg_box_bootstrap hq.1.1 hq.2.1.1
    (hfc.mono hrectD) (hggc.mono hrectD) h0 (by
      intro U hU V hV hboot
      let Q := localBackgroundRegion u0 v0 (bgEpsilon (-Λ) (O (u0, 0))) s U V
      have hQP : Q ⊆ P := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
      have hQrect : Q ⊆ Icc u0 U ×ˢ Icc 0 V :=
        fun p hp => ⟨⟨hp.1.1, hp.2.2.2.1⟩, hp.2.1.1, hp.2.2.2.2⟩
      have hA1 : ∀ p ∈ Q, partialV D r p ≤ 100 * Real.exp (-b (p.1, 0)) := by
        intro p hp
        have hh := (div_le_iff₀ (mul_pos (by norm_num) (hreg _ (hline p.1 hp.1)))).mp
          (hboot p (hQrect hp)).1
        change partialV D r p ≤ 100 * (2 * partialV D r (p.1, 0)) at hh
        rw [hexp p.1 hp.1] at hh
        exact hh
      have hA2 : ∀ p ∈ Q, gamma p ≤ 100 * gamma (p.1, 0) := by
        intro p hp
        exact (div_le_iff₀ (hgp _ (hline p.1 hp.1))).mp (hboot p (hQrect hp)).2
      have hInit := bg_local_initial_delta hΛ hu0 hv1 hs hreg hin hout' hm0
        vGamma hvGamma hgammaEdge U V hA1 hA2
      have hEta : ∀ p ∈ Q,
          bgEta (-Λ) (hawkingMass Λ D O r) r p ≤ bgDelta r p ∧
          bgDelta r p ≤ 200 * p.2 * |p.1| / u0 ^ 2 := by
        intro p hp
        have hh := hInit.2.2.2.2 p hp
        exact ⟨hη p (hPsub (hQP hp)) (hh.1.trans (hh.2.1.trans hh.2.2)),
          hh.1.trans hh.2.1⟩
      have hGeo := bg_local_geometry hΛ hu0 hv1 hs hreg hin hout' hm0
        vGamma hvGamma hgammaEdge U V hA1 hA2 hEta
      have hA1new := bg_local_improve_a1 hΛ hu0 hv1 hs hreg hin hout' hm0
        vGamma hvGamma U V hGeo
      intro p hp
      have hpP := hrectP ⟨⟨hp.1.1, hp.1.2.trans hU.2⟩, hp.2.1, hp.2.2.trans hV.2⟩
      have hpQ : p ∈ Q := ⟨hpP.1, hpP.2.1, hpP.2.2, hp.1.2, hp.2.2⟩
      constructor
      · apply (div_le_iff₀ (mul_pos (by norm_num) (hreg _ (hline p.1 hpP.1)))).mpr
        change partialV D r p ≤ 1 * (2 * partialV D r (p.1, 0))
        rw [one_mul, hexp p.1 hpP.1]
        exact (hA1new p hpQ).2.2.2
      · apply (div_le_iff₀ (hgp _ (hline p.1 hpP.1))).mpr
        have he : Real.exp (1 / 2) ≤ 2 := by
          have hh := Real.exp_le_exp.mpr (show (1 / 2 : ℝ) ≤ Real.log 2 by
            linarith [Real.log_two_gt_d9])
          simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hh
        exact (hGeo p hpQ).2.2.2.1.2.trans
          (mul_le_mul_of_nonneg_right he (hgp _ (hline p.1 hpP.1)).le))
  have hqclose := hclose q ⟨⟨hq.1.1, le_rfl⟩, hq.2.1.1, le_rfl⟩
  exact ⟨by
      have hh := (div_le_iff₀ (mul_pos (by norm_num) (hreg _ (hline q.1 hq.1)))).mp hqclose.1
      change partialV D r q ≤ 1 * (2 * partialV D r (q.1, 0)) at hh
      rw [one_mul, hexp q.1 hq.1] at hh
      exact hh,
    (div_le_iff₀ (hgp _ (hline q.1 hq.1))).mp hqclose.2⟩

end CriticalCollapse.BpChainA
