module

public import CriticalCollapse.Proofs.Prio17.Chart

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.Prio17
open Set Filter Topology Bpx292 Model2
open BpChainC.General

/-- Graph node BP-GAUGE, normalization and background-lapse clauses
: the common incoming cone is vbar = 0 with
2r = -ubar, and the outgoing data cone is ubar = -vStar with
2r = vbar + vStar. The source constant a0 is strictly positive and is
formed solely from the background. -/
theorem bpGauge_coneNormalizations_development {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 3 Λ R φd D Ω2 r φ)
    (hline : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      Ω2 (u, vStar) = Ω0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      φ (u, vStar) = φ0Dev (u, vStar)) :
    (∀ uBar ∈ Ico (-vStar) 0,
      (uBar, 0) ∈ barD r0 vStar D ∧ 2 * barPull r0 vStar r (uBar, 0) = -uBar) ∧
    (∀ vBar ∈ Icc 0 (2 * R - vStar),
      (-vStar, vBar) ∈ barD r0 vStar D ∧
        2 * barPull r0 vStar r (-vStar, vBar) = vBar + vStar) ∧
    0 < barO r0 vStar Ω0 (-vStar, 0) := by
  obtain ⟨hf, hnormal⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  obtain ⟨-, -, hzero, -⟩ := bpGauge_regularity hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have hi0 : incomingInverse r0 vStar (-vStar) = 0 := by
    have he := hf.leftInvOn (show 0 ∈ Ico (0 : ℝ) vStar from ⟨le_rfl, hvStar.1⟩)
    rw [hzero] at he
    exact he
  refine ⟨?_, ?_, ?_⟩
  · intro uBar huBar
    have hu := hf.mapsTo_inv huBar
    obtain ⟨hpD, -, hr, -⟩ := hline (incomingInverse r0 vStar uBar) hu
    refine ⟨?_, ?_⟩
    · refine ⟨(incomingInverse r0 vStar uBar, vStar), ⟨hpD, (show vStar ≤ (incomingInverse r0 vStar uBar, vStar).2 from le_rfl)⟩, ?_⟩
      simp only [barMap, hf.rightInvOn huBar, sub_self]
    · dsimp only [barPull]
      rw [zero_add, hr]
      exact hnormal uBar huBar
  · intro vBar hvBar
    have hv : vBar + vStar ∈ Icc 0 (2 * R) := ⟨by linarith [hvBar.1, hvStar.1], by linarith [hvBar.2]⟩
    have hpC : (0, vBar + vStar) ∈ initialCone R := ⟨rfl, hv⟩
    have hpD := hd.2.2.2.2.1 hpC
    refine ⟨?_, ?_⟩
    · refine ⟨(0, vBar + vStar), ⟨hpD, by change vStar ≤ vBar + vStar; linarith [hvBar.1]⟩, ?_⟩
      simp only [barMap, hzero, add_sub_cancel_right]
    · dsimp only [barPull]
      rw [hi0]
      have hr := (hd.2.2.2.2.2.2.2.2 (0, vBar + vStar) hpC).1
      linarith
  · have hpD : (0, vStar) ∈ D₀ := hm0.1.2.2.2.2.1 ⟨rfl, hvStar.1.le, hvStar.2.le⟩
    have hΩ := hm0.1.2.2.2.2.2.1.2.2.2.2.2.1 _ hpD
    have hder := hf.derivWithin_pos (by norm_num : 1 ≤ 4) (show 0 ∈ Ico (0 : ℝ) vStar from ⟨le_rfl, hvStar.1⟩)
    dsimp only [barO, barPull]
    rw [hi0, zero_add]
    exact div_pos hΩ hder

/-- BP-INST#theta-integral-lower-bound, initial trace transported to the
actual bar gauge. The original
within-domain theta derivatives are transported by the proved covariance. -/
theorem theta_bar_cone_shift_development {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r φ : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar}) (lam : ℝ)
    (hd : IsDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D O r φ)
    (hDu : ∀ q ∈ D, q.1 < vStar) {v : ℝ} (hv : v ∈ Icc 0 (2*R-vStar)) :
    barTheta r0 vStar D r φ (-vStar,v) -
      barTheta r0 vStar D₀ r0 φ0Dev (-vStar,v) = lam*v^p := by
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have hcov0 := bpGauge_covariance_development hΛ hvStar hD₀Dom hm0 hm0.1 hDu0
  have hcov := bpGauge_covariance_development hΛ hvStar hD₀Dom hm0 hd hDu
  have hvFull : v+vStar ∈ Icc 0 (2*R) := ⟨by linarith [hv.1,hvStar.1], by linarith [hv.2]⟩
  have hpC : ((0 : ℝ), v+vStar) ∈ initialCone R := ⟨rfl,hvFull⟩
  have hp0 := hm0.1.2.2.2.2.1 hpC
  have hp := hd.2.2.2.2.1 hpC
  have hge : vStar ≤ (0,v+vStar).2 := by dsimp; linarith [hv.1]
  obtain ⟨-, -, hz, -⟩ := bpGauge_regularity hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have hmap : barMap r0 vStar (0,v+vStar) = (-vStar,v) := by simp [barMap,hz]
  have ht0 := (hcov0.2 _ hp0 hge).2.2.2.2.1
  have ht := (hcov.2 _ hp hge).2.2.2.2.1
  rw [hmap] at ht0 ht
  rw [ht0,ht]
  have hshift := theta_cone_shift hpExp hvStar hm0.1 lam hd
    (show v+vStar ∈ Icc vStar (2*R) from ⟨by linarith [hv.1],hvFull.2⟩)
  simpa only [add_sub_cancel_right] using hshift


end CriticalCollapse.Prio17
