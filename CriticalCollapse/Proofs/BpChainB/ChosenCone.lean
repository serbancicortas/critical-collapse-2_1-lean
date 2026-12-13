module

public import CriticalCollapse.Proofs.BpChainB.BackgroundSource
public import CriticalCollapse.Proofs.BpChainB.LandedExact
public import CriticalCollapse.Proofs.BpChainB.ConeSource

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom MeasureTheory

/-- Graph node BP-PERT-a#cone-inequalities,:
all F1-F8 on the actual incoming cone, with full BP-BS proved internally. -/
theorem bpPertA_coneInequalities_source {Λ RSource vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*RSource)) {datum : ℝ → ℝ}
    {DBase : Set (ℝ × ℝ)} {OBase rBase phiBase : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ RSource datum DBase OBase rBase phiBase)
    (hD0 : DBase = {q ∈ domainOfDependence RSource | q.1 < vStar})
    (hNotrap : ∀ q ∈ DBase, 0 < partialV DBase rBase q)
    (hBlowup : Tendsto (fun t => phiBase (t,t)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun t => hawkingMass Λ DBase OBase rBase (t,vStar))
      (𝓝[<] vStar) (𝓝 1)) :
    let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
    let O := barO rBase vStar OBase
    let r := barPull rBase vStar rBase
    let A := O (-vStar,0)
    let L := -Λ
    let u0 := -vStar
    let gamma := fun u => Model2.renormLapse E O r (u,0)
    let b := fun u => coneB L u0 E O r (u,0)
    let s := coneS L u0 E O r
    let x := coneX u0 E O r
    ∀ u ∈ Ico u0 0,
      Real.exp (-b u) * gamma u ≤ 2 * A ∧
      1 ≤ (L / 8) * u ^ 2 * gamma u ∧
      (Real.exp (-b u) ≤ (u / u0) ^ 2 ∧ 0 ≤ b u) ∧
      (∫ t in u0..u, t ^ 2 * gamma t) = (16 / L) * s u ∧
      HasDerivWithinAt b ((L / 4) * |u| * gamma u) (Ico u0 0) u ∧
      ((∫ t in u0..u, |t| * gamma t * Real.exp (b t)) = (4 / L) * (Real.exp (b u) - 1) ∧
        (∫ t in u0..u, |t| * gamma t * Real.exp (b t)) ≤ (4 / L) * Real.exp (b u)) ∧
      ((∫ t in u0..u, Real.exp (b t)) ≤ |u0| * Real.exp (b u) ∧
        (∫ t in u0..u, gamma t * Real.exp (-b t)) ≤ 2 * A * |u0|) ∧
      (∀ t ∈ Icc u0 u, Real.exp (-b u / 2) ≤ Real.exp (-b t / 2) ∧
        |t| ^ (3 / 2 : ℝ) ≤ t ^ 2 * |u| ^ (-1 / 2 : ℝ)) ∧
      Real.exp (-b u / 2) * x u ≤ Real.sqrt (2 * A) * |u| ^ (-1 / 2 : ℝ) * (16 / L) * s u ∧
      (Real.sqrt (|u| * gamma u) * Real.exp (-b u) * x u ≤ (32 * A / L) * s u ∧
        |u| * gamma u * Real.exp (-b u) * x u ≤ (32 * A / L) * s u * Real.sqrt (|u| * gamma u)) ∧
      |u| * gamma u * Real.exp (-b u) * x u ≤
        (16 * Real.sqrt (2 * A) / L) * s u * |u| ^ (1 / 2 : ℝ) * gamma u * Real.exp (-b u / 2) ∧
      Real.exp (-b u) * (|u| * gamma u) ^ (3 / 2 : ℝ) ≤
        |u0| * Real.sqrt (2 * A) * Real.exp (-b u / 2) * |u| ^ (1 / 2 : ℝ) * gamma u ∧
      |u| * gamma u ≤ 2 * A * |u0| * Real.exp (b u) ∧
      MonotoneOn b (Ico u0 0) ∧ MonotoneOn s (Ico u0 0) ∧
        MonotoneOn x (Ico u0 0) ∧ AntitoneOn (fun t => O (t,0)) (Ico u0 0) := by
  dsimp only
  have hE := BpChainC.bar_background_domain hΛ hvStar hm0 hD0
  have hDu0 : ∀ q ∈ DBase, q.1 < vStar := fun _ hq => (hD0 ▸ hq).2
  have hcov := Prio17.bpGauge_covariance_development hΛ hvStar hD0 hm0 hm0.1 hDu0
  have hb : IsDoubleNullSolution 2 (-(-Λ))
      (Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar))
      (barO rBase vStar OBase) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) := by
    simpa only [hE,neg_neg] using BpChainA.solution_two_of_three hcov.1
  have hA : 0 < barO rBase vStar OBase (-vStar,0) :=
    hb.2.2.2.2.2.1 _ ⟨⟨le_rfl,neg_lt_zero.mpr hvStar.1⟩,le_rfl,by linarith only [hvStar.2]⟩
  obtain ⟨_,hn⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD0
  have hnorm : ∀ u ∈ Ico (-vStar) 0, barPull rBase vStar rBase (u,0) = -u/2 := by
    intro u hu
    have hh := hn u hu
    dsimp only [barPull]; rw [zero_add]; linarith only [hh]
  exact bpPertA_coneInequalities_of_inputs (neg_pos.mpr hΛ)
    (neg_lt_zero.mpr hvStar.1) (by linarith only [hvStar.2]) hA
    _ _ _ hb hnorm (bpBs_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass)

end CriticalCollapse.BpChainB
