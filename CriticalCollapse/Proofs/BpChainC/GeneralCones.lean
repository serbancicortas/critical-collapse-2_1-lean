module

public import CriticalCollapse.Proofs.BpChainC.GeneralData
public import CriticalCollapse.Proofs.BpChainC.GeneralGauge
public import CriticalCollapse.Proofs.BpChainC.ConeTheta

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Bpx292 Model2

/-- Graph node BP-GAUGE, normalization and background-lapse clauses
: the common incoming cone is vbar = 0 with
2r = -ubar, and the outgoing data cone is ubar = -vStar with
2r = vbar + vStar. The source constant a0 is strictly positive and is
formed solely from the background. -/
theorem bpGauge_coneNormalizations_of_reduction {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R φd D Ω2 r φ)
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
    have hpD := hm.1.2.2.2.2.1 hpC
    refine ⟨?_, ?_⟩
    · refine ⟨(0, vBar + vStar), ⟨hpD, by change vStar ≤ vBar + vStar; linarith [hvBar.1]⟩, ?_⟩
      simp only [barMap, hzero, add_sub_cancel_right]
    · dsimp only [barPull]
      rw [hi0]
      have hr := (hm.1.2.2.2.2.2.2.2.2 (0, vBar + vStar) hpC).1
      linarith
  · have hpD : (0, vStar) ∈ D₀ := hm0.1.2.2.2.2.1 ⟨rfl, hvStar.1.le, hvStar.2.le⟩
    have hΩ := hm0.1.2.2.2.2.2.1.2.2.2.2.2.1 _ hpD
    have hder := hf.derivWithin_pos (by norm_num : 1 ≤ 4) (show 0 ∈ Ico (0 : ℝ) vStar from ⟨le_rfl, hvStar.1⟩)
    dsimp only [barO, barPull]
    rw [hi0, zero_add]
    exact div_pos hΩ hder

/-- Auxiliary for BP-theta: the full
closed-interval derivative on the upper interval includes the cutoff. -/
theorem profile_derivWithin_above {p : ℕ} (hpExp : 2 ≤ p) {rhoStar rIn x : ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn) (hx : x ∈ Icc rhoStar rIn) :
    derivWithin (Chi.profile p rhoStar) (Icc 0 rIn) x =
      (2 : ℝ) ^ p * (x - rhoStar) ^ p / Real.sqrt x := by
  have hd := (Chi.profile_contDiffOn_one (p := p) (by omega) hs hr).differentiableOn
    (by norm_num) x (show x ∈ Icc 0 rIn from ⟨hs.le.trans hx.1, hx.2⟩)
  rw [← derivWithin_subset (Icc_subset_Icc hs.le le_rfl)
    (uniqueDiffOn_Icc hr x hx) hd]
  exact Chi.profile_derivWithin_upper hs hr hx

/-- Auxiliary for BP-theta: the derivative
of BP-FAM is the sum of the background and perturbation derivatives. -/
theorem family_derivWithin {p : ℕ} (hpExp : 2 ≤ p) {phiZero : ℝ → ℝ} {rhoStar rIn lambda x : ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn)
    (hphi : ContDiffOn ℝ 3 phiZero (Icc 0 rIn)) (hx : x ∈ Icc 0 rIn) :
    derivWithin (phiLam p phiZero (2*rhoStar) lambda) (Icc 0 rIn) x =
      derivWithin phiZero (Icc 0 rIn) x +
        lambda * derivWithin (Chi.profile p rhoStar) (Icc 0 rIn) x := by
  unfold phiLam
  rw [show (2*rhoStar)/2=rhoStar by ring]
  have hd0 := (hphi.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hdc := ((Chi.profile_contDiffOn_one (p := p) (by omega) hs hr).differentiableOn
    (by norm_num) x hx).hasDerivWithinAt
  exact (hd0.add (hdc.const_mul lambda)).derivWithin
    (uniqueDiffOn_Icc (hs.trans hr) x hx)

/-- Graph node BP-theta: the theta shift
holds on the entire closed exterior interval, including both endpoints. -/
theorem bpTheta_closedExterior {p : ℕ} (hpExp : 2 ≤ p) {phiZero : ℝ → ℝ} {rhoStar rIn lambda x : ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn)
    (hphi : ContDiffOn ℝ 3 phiZero (Icc 0 rIn)) (hx : x ∈ Icc rhoStar rIn) :
    Real.sqrt x * derivWithin (phiLam p phiZero (2*rhoStar) lambda) (Icc 0 rIn) x =
      Real.sqrt x * derivWithin phiZero (Icc 0 rIn) x +
        lambda * (2 * (x - rhoStar)) ^ p := by
  rw [family_derivWithin hpExp hs hr hphi ⟨hs.le.trans hx.1, hx.2⟩,
    profile_derivWithin_above hpExp hs hr hx]
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 (hs.trans_le hx.1)).ne'
  field_simp
  simp only [mul_pow]
  ring

/-- BP-INST#theta-integral-lower-bound, initial trace ( and L.753): the exact theta shift on the outgoing source cone.
The formula holds for every real lambda, without a sign restriction. -/
theorem theta_cone_shift {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hvStar : vStar ∈ Ioo 0 (2*R))
    {φ₀ : ℝ → ℝ} {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r φ : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev) (lam : ℝ)
    (hd : IsDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D O r φ)
    {v : ℝ} (hv : v ∈ Icc vStar (2*R)) :
    renormDvPhi D r φ (0,v) - renormDvPhi D₀ r0 φ0Dev (0,v) = lam*(v-vStar)^p := by
  have hvFull : v ∈ Icc 0 (2*R) := ⟨hvStar.1.le.trans hv.1, hv.2⟩
  have hp : (0,v) ∈ initialCone R := ⟨rfl,hvFull⟩
  have hc := bpTheta_closedExterior hpExp (lambda := lam)
    (by linarith [hvStar.1] : 0 < vStar/2) (by linarith [hvStar.2] : vStar/2 < R)
    (development_datum_contDiff hd0)
    (show v/2 ∈ Icc (vStar/2) R from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  unfold renormDvPhi
  rw [(BpTheta2.gt06_coneRadiusAndScalar hd hp).1, (BpTheta2.gt06_coneRadiusAndScalar hd0 hp).1,
    BpTheta2.gt06_coneScalarDerivative hd hvFull, BpTheta2.gt06_coneScalarDerivative hd0 hvFull,
    BpTheta2.gt06_coneRadiusDerivative hd hvFull, BpTheta2.gt06_coneRadiusDerivative hd0 hvFull]
  change Real.sqrt (v/2) * (derivWithin (phiLam p φ₀ vStar lam) (Icc 0 R) (v/2)/2) / (1/2) -
    Real.sqrt (v/2) * (derivWithin φ₀ (Icc 0 R) (v/2)/2) / (1/2) = _
  have hf : phiLam p φ₀ (2*(vStar/2)) lam = phiLam p φ₀ vStar lam := by congr 2; ring
  rw [hf] at hc
  have hpw : 2*(v/2-vStar/2)=v-vStar := by ring
  rw [hpw] at hc
  nlinarith [hc]

/-- BP-INST#theta-integral-lower-bound, initial trace transported to the
actual bar gauge. The original
within-domain theta derivatives are transported by the proved covariance. -/
theorem theta_bar_cone_shift {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r φ : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar}) (lam : ℝ)
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D O r φ)
    (hDu : ∀ q ∈ D, q.1 < vStar) {v : ℝ} (hv : v ∈ Icc 0 (2*R-vStar)) :
    barTheta r0 vStar D r φ (-vStar,v) -
      barTheta r0 vStar D₀ r0 φ0Dev (-vStar,v) = lam*v^p := by
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have hdatum : phiLam p φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hdatum.symm ▸ hm0
  have hcov0 := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0
  have hcov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm hDu
  have hvFull : v+vStar ∈ Icc 0 (2*R) := ⟨by linarith [hv.1,hvStar.1], by linarith [hv.2]⟩
  have hpC : ((0 : ℝ), v+vStar) ∈ initialCone R := ⟨rfl,hvFull⟩
  have hp0 := hm0.1.2.2.2.2.1 hpC
  have hp := hm.1.2.2.2.2.1 hpC
  have hge : vStar ≤ (0,v+vStar).2 := by dsimp; linarith [hv.1]
  obtain ⟨-, -, hz, -⟩ := bpGauge_regularity hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have hmap : barMap r0 vStar (0,v+vStar) = (-vStar,v) := by simp [barMap,hz]
  have ht0 := (hcov0.2 _ hp0 hge).2.2.2.2.1
  have ht := (hcov.2 _ hp hge).2.2.2.2.1
  rw [hmap] at ht0 ht
  rw [ht0,ht]
  have hshift := theta_cone_shift hpExp hvStar hm0.1 lam hm.1
    (show v+vStar ∈ Icc vStar (2*R) from ⟨by linarith [hv.1],hvFull.2⟩)
  simpa only [add_sub_cancel_right] using hshift

end CriticalCollapse.BpChainC.General
