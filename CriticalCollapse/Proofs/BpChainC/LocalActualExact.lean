module

public import CriticalCollapse.Proofs.BpChainC.LocalConeMatching
public import CriticalCollapse.Proofs.BpChainB.InitialCone

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292

/-- BP-PERT-LOC#exact-representations,:
the full six representations on a regular rectangle in the actual bar gauge.
All matching and outgoing data are proved from the original development.
The rectangle and its regularity are the local geometric setup. -/
theorem bpPertLoc_actual_exact {p : ℕ} (hp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (lam : ℝ) (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D O r phi)
    {uTop w : ℝ} (huTop : uTop ∈ Ico (-vStar) 0) (hw : w ∈ Icc 0 (2*R-vStar))
    (hKD : Icc (-vStar) uTop ×ˢ Icc 0 w ⊆ barD r0 vStar D)
    (hrl : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 w, 0 < barPull r0 vStar r q)
    (hr0 : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 w, 0 < barPull r0 vStar r0 q)
    (hrvl : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 w,
      0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q) :
    let DB := barD r0 vStar D
    let EB := barD r0 vStar D₀
    let OB := barO r0 vStar O
    let rB := barPull r0 vStar r
    let phiB := barPull r0 vStar phi
    let O0B := barO r0 vStar Ω0
    let r0B := barPull r0 vStar r0
    let phi0B := barPull r0 vStar φ0Dev
    let R := Icc (-vStar) uTop ×ˢ Icc 0 w
    let g0 := renormLapse EB O0B r0B
    let gl := renormLapse DB OB rB
    let theta0 := renormDvPhi EB r0B phi0B
    let thetal := renormDvPhi DB rB phiB
    let bl := BpChainB.coneB (-Λ) (-vStar) DB OB rB
    (∀ q ∈ R,
      thetal q - theta0 q = Real.exp (bl q) *
        (lam * q.2 ^ p + ∫ t in (-vStar)..q.1, BpChainB.perturbationError (-Λ) EB DB O0B r0B phi0B OB rB phiB (t,q.2) * Real.exp (-bl (t,q.2))) ∧
      partialV DB rB q / partialV EB r0B q = Real.exp (-((-Λ) / 2) * ∫ t in (-vStar)..q.1,
        (rB (t,q.2) * gl (t,q.2) - r0B (t,q.2) * g0 (t,q.2))) ∧
      rB q - r0B q = (∫ t in (0 : ℝ)..q.2, (partialV DB rB (q.1,t) - partialV EB r0B (q.1,t))) ∧
      Real.log (gl q) - Real.log (g0 q) = (∫ t in (0 : ℝ)..q.2,
        (thetal (q.1,t) ^ 2 * partialV DB rB (q.1,t) - theta0 (q.1,t) ^ 2 * partialV EB r0B (q.1,t))) ∧
      partialU DB rB q - partialU EB r0B q = (∫ t in (0 : ℝ)..q.2,
        (-((-Λ) / 2) * rB (q.1,t) * gl (q.1,t) * partialV DB rB (q.1,t) -
          (-((-Λ) / 2) * r0B (q.1,t) * g0 (q.1,t) * partialV EB r0B (q.1,t)))) ∧
      Real.sqrt (rB q) * partialU DB phiB q - Real.sqrt (r0B q) * partialU EB phi0B q =
        -(∫ t in (0 : ℝ)..q.2, (partialU DB rB (q.1,t) * partialV DB rB (q.1,t) * thetal (q.1,t) / (2 * rB (q.1,t)) -
          partialU EB r0B (q.1,t) * partialV EB r0B (q.1,t) * theta0 (q.1,t) / (2 * r0B (q.1,t))))) ∧
      ∀ v ∈ Icc 0 w, rB ((-vStar),v) - r0B ((-vStar),v) = 0 ∧
        partialV DB rB ((-vStar),v) - partialV EB r0B ((-vStar),v) = 0 ∧ thetal ((-vStar),v) - theta0 ((-vStar),v) = lam * v ^ p := by
  dsimp only
  have red := bpRed_background hΛ hvStar ⟨hD₀Dom,hm0⟩ hBlowup lam hm
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have h00 : phiLam p φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := h00.symm ▸ hm0
  have cov := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm red.2.2.1
  have cov0 := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0
  have hs := BpChainA.solution_two_of_three cov.1
  have hs0 := BpChainA.solution_two_of_three cov0.1
  have hE := bar_background_domain hΛ hvStar hm0 hD₀Dom
  have hKE : Icc (-vStar) uTop ×ˢ Icc 0 w ⊆ barD r0 vStar D₀ := by
    intro q hq
    rw [hE]
    exact ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans hw.2⟩
  have hrv0 : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 w,
      0 < partialV (barD r0 vStar D₀) (barPull r0 vStar r0) q := by
    intro q hq
    obtain ⟨z,⟨hz,hzv⟩,he⟩ := hKE hq
    rw [← he,(cov0.2 z hz hzv).2.2.1]
    exact hNotrap z hz
  have matching := bpPertLoc_incoming_matching hΛ hvStar hm0 hD₀Dom hNotrap hBlowup lam hm
  have normL := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm red.2.2.2
  have line0 : ∀ u ∈ Ico 0 vStar, (u,vStar) ∈ D₀ ∧ Ω0 (u,vStar)=Ω0 (u,vStar) ∧
      r0 (u,vStar)=r0 (u,vStar) ∧ φ0Dev (u,vStar)=φ0Dev (u,vStar) := by
    intro u hu
    exact ⟨by rw [hD₀Dom]; exact ⟨⟨hu.1,hu.2.le,hvStar.2.le⟩,hu.2⟩,rfl,rfl,rfl⟩
  have norm0 := bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm00 line0
  have hwidth : 0 < 2*R-vStar := by linarith [hvStar.2]
  have hnormL : ∀ t ∈ Icc 0 (2*R-vStar), barPull r0 vStar r (-vStar,t) = (t-(-vStar))/2 := by
    intro t ht
    linarith [(normL.2.1 t ht).2]
  have hnorm0 : ∀ t ∈ Icc 0 (2*R-vStar), barPull r0 vStar r0 (-vStar,t) = (t-(-vStar))/2 := by
    intro t ht
    linarith [(norm0.2.1 t ht).2]
  have hdvl := BpChainB.normalized_cone_dv (L := -Λ) (by simpa only [neg_neg] using hs) hwidth (fun t ht => (normL.2.1 t ht).1) hnormL
  have hdv0 := BpChainB.normalized_cone_dv (L := -Λ) (by simpa only [neg_neg] using hs0) hwidth (fun t ht => (norm0.2.1 t ht).1) hnorm0
  apply BpChainB.exact_representations_on_rectangle (L := -Λ)
    (by simpa only [neg_neg] using hs) (by simpa only [neg_neg] using hs0) hKD hKE
    (fun q hq => bar_mem_closure_interior hΛ hvStar hm0 hD₀Dom hm.1 red.2.2.1 (hKD hq))
    (fun q hq => bar_mem_closure_interior hΛ hvStar hm0 hD₀Dom hm0.1 hDu0 (hKE hq))
    hrl hr0 hrvl hrv0
  · intro u hu
    have hh := matching u ⟨hu.1,hu.2.trans_lt huTop.2⟩
    exact ⟨hh.2.1.trans hh.2.2.1.symm,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1⟩
  · intro v hv
    have hv' : v ∈ Icc 0 (2*R-vStar) := ⟨hv.1,hv.2.trans hw.2⟩
    refine ⟨(hnormL v hv').trans (hnorm0 v hv').symm,hdvl v hv',hdv0 v hv',?_⟩
    exact theta_bar_cone_shift hp hΛ hvStar hm0 hD₀Dom lam hm red.2.2.1 hv'

end CriticalCollapse.BpChainC.General
