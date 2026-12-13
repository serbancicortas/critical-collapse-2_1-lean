module

public import CriticalCollapse.Proofs.BpTheta2.BPTheta
public import CriticalCollapse.Proofs.Bpx292.GaugeCovariance

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Bpx292 Model2

/-- BP-INST#theta-integral-lower-bound, source data regularity:
a classical development induces C3 data on the entire closed cone interval. -/
theorem development_datum_contDiff {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {O r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 3 Λ R φd D O r φ) :
    ContDiffOn ℝ 3 φd (Icc 0 R) := by
  have hm : MapsTo (fun x : ℝ => ((0 : ℝ), 2*x)) (Icc 0 R) D := by
    intro x hx
    exact hd.2.2.2.2.1 ⟨rfl, by linarith [hx.1], by linarith [hx.2]⟩
  have hc := hd.2.2.2.2.2.1.2.2.2.2.1.comp (by fun_prop : ContDiffOn ℝ 3
    (fun x : ℝ => ((0 : ℝ), 2*x)) (Icc 0 R)) hm
  apply hc.congr
  intro x hx
  have hv := (hd.2.2.2.2.2.2.2.2 (0,2*x)
    ⟨rfl, by linarith [hx.1], by linarith [hx.2]⟩).2
  simpa using hv.symm

/-- BP-INST#theta-integral-lower-bound, initial trace ( and L.753): the exact theta shift on the outgoing source cone.
The formula holds for every real lambda, without a sign restriction. -/
theorem theta_cone_shift {Λ R vStar : ℝ} (hvStar : vStar ∈ Ioo 0 (2*R))
    {φ₀ : ℝ → ℝ} {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r φ : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev) (lam : ℝ)
    (hd : IsDevelopment 3 Λ R (phiLam φ₀ vStar lam) D O r φ)
    {v : ℝ} (hv : v ∈ Icc vStar (2*R)) :
    renormDvPhi D r φ (0,v) - renormDvPhi D₀ r0 φ0Dev (0,v) = lam*(v-vStar)^5 := by
  have hvFull : v ∈ Icc 0 (2*R) := ⟨hvStar.1.le.trans hv.1, hv.2⟩
  have hp : (0,v) ∈ initialCone R := ⟨rfl,hvFull⟩
  have hc := BpTheta2.bpTheta_closedExterior (lambda := lam)
    (by linarith [hvStar.1] : 0 < vStar/2) (by linarith [hvStar.2] : vStar/2 < R)
    (development_datum_contDiff hd0)
    (show v/2 ∈ Icc (vStar/2) R from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  unfold renormDvPhi
  rw [(BpTheta2.gt06_coneRadiusAndScalar hd hp).1, (BpTheta2.gt06_coneRadiusAndScalar hd0 hp).1,
    BpTheta2.gt06_coneScalarDerivative hd hvFull, BpTheta2.gt06_coneScalarDerivative hd0 hvFull,
    BpTheta2.gt06_coneRadiusDerivative hd hvFull, BpTheta2.gt06_coneRadiusDerivative hd0 hvFull]
  change Real.sqrt (v/2) * (derivWithin (phiLam φ₀ vStar lam) (Icc 0 R) (v/2)/2) / (1/2) -
    Real.sqrt (v/2) * (derivWithin φ₀ (Icc 0 R) (v/2)/2) / (1/2) = _
  have hf : BpTheta2.family φ₀ (vStar/2) lam = phiLam φ₀ vStar lam := rfl
  rw [hf] at hc
  have hpw : 2*(v/2-vStar/2)=v-vStar := by ring
  rw [hpw] at hc
  nlinarith [hc]

/-- BP-INST#theta-integral-lower-bound, initial trace transported to the
actual bar gauge. The original
within-domain theta derivatives are transported by the proved covariance. -/
theorem theta_bar_cone_shift {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r φ : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar}) (lam : ℝ)
    (hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D O r φ)
    (hDu : ∀ q ∈ D, q.1 < vStar) {v : ℝ} (hv : v ∈ Icc 0 (2*R-vStar)) :
    barTheta r0 vStar D r φ (-vStar,v) -
      barTheta r0 vStar D₀ r0 φ0Dev (-vStar,v) = lam*v^5 := by
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have hdatum : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hdatum.symm ▸ hm0
  have hcov0 := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 0 hm00 hDu0
  have hcov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 lam hm hDu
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
  have hshift := theta_cone_shift hvStar hm0.1 lam hm.1
    (show v+vStar ∈ Icc vStar (2*R) from ⟨by linarith [hv.1],hvFull.2⟩)
  simpa only [add_sub_cancel_right] using hshift

end CriticalCollapse.BpChainC
