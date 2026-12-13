module

public import CriticalCollapse.Proofs.BpChainA.ModelContext
public import CriticalCollapse.Proofs.BpChainA.Corner
public import CriticalCollapse.Proofs.BpChainA.Initial
public import CriticalCollapse.Proofs.BpChainA.Geometry
public import CriticalCollapse.Proofs.BpChainA.ImproveA1
public import CriticalCollapse.Proofs.BpChainA.EnergyApplication
public import CriticalCollapse.Proofs.BpChainA.Background

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2 Bpx292

/-- Graph node BP-BG#initial-values-delta: full source
conclusion for the actual common bar-gauge background. All intrinsic strip
hypotheses are derived from complete model predecessors. -/
theorem bpBg_initial_values_delta_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    (A1 : ∀ q ∈ backgroundRegion (-vStar) (bgWidth (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0)) (-vStar) (2 * R - vStar) vGamma)
      (bgEpsilon (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0))) (stripS (-Λ) (-vStar) (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0)),
      partialV (barD r0 vStar D₀) (barPull r0 vStar r0) q ≤
        100 * Real.exp (-stripB (-Λ) (-vStar) (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) (q.1, 0)))
    (A2 : ∀ q ∈ backgroundRegion (-vStar) (bgWidth (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0)) (-vStar) (2 * R - vStar) vGamma)
      (bgEpsilon (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0))) (stripS (-Λ) (-vStar) (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0)),
      renormLapse (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) q ≤
        100 * renormLapse (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) (q.1, 0)) :
    let D := barD r0 vStar D₀
    let gamma := renormLapse D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let b := stripB (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let s := stripS (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let eps5 := bgEpsilon (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0))
    let v0 := bgWidth (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0)) (-vStar) (2 * R - vStar) vGamma
    let P := backgroundRegion (-vStar) v0 eps5 s
    0 < eps5 ∧ 0 < v0 ∧
    (∀ u ∈ Ico (-vStar) 0, partialV D (barPull r0 vStar r0) (u, 0) ≤ Real.exp (-b (u, 0))) ∧
    (∀ v ∈ Icc 0 v0, partialV D (barPull r0 vStar r0) ((-vStar), v) = 1 / 2 ∧ gamma ((-vStar), v) ≤ 2 * gamma ((-vStar), 0)) ∧
    (∀ q ∈ P, bgDelta (barPull r0 vStar r0) q ≤ 200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1| ∧
      200 * Real.exp (-b (q.1, 0)) * q.2 / |q.1| ≤ 200 * q.2 * |q.1| / (-vStar) ^ 2 ∧
      200 * q.2 * |q.1| / (-vStar) ^ 2 ≤ 1 / 10) := by
  obtain ⟨hE, hm, hs, hreg, hin, hout, hm0⟩ :=
    bg_model_context_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE
  have hout' : ∀ v ∈ Icc 0 (2 * R - vStar),
      barPull r0 vStar r0 (-vStar, v) = (v - -vStar) / 2 := by
    simpa only [sub_neg_eq_add] using hout
  simp only [hE] at hgammaEdge A1 A2 ⊢
  exact bg_initial_delta_on_strip hΛ (neg_neg_iff_pos.mpr hvStar.1)
    (by linarith [hvStar.2]) hs hreg hin hout' hm0 vGamma hvGamma hgammaEdge A1 A2

/-- Graph node BP-BG#geometry-improve-A2: full source
conclusion for the actual common bar-gauge background. All intrinsic strip
hypotheses are derived from complete model predecessors. -/
theorem bpBg_geometry_improve_A2_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    (A1 : ∀ q ∈ backgroundRegion (-vStar) (bgWidth (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0)) (-vStar) (2 * R - vStar) vGamma)
      (bgEpsilon (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0))) (stripS (-Λ) (-vStar) (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0)),
      partialV (barD r0 vStar D₀) (barPull r0 vStar r0) q ≤
        100 * Real.exp (-stripB (-Λ) (-vStar) (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) (q.1, 0)))
    (A2 : ∀ q ∈ backgroundRegion (-vStar) (bgWidth (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0)) (-vStar) (2 * R - vStar) vGamma)
      (bgEpsilon (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0))) (stripS (-Λ) (-vStar) (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0)),
      renormLapse (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) q ≤
        100 * renormLapse (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0) (q.1, 0))
    (BP_BG_eta_le_delta :
      let D := barD r0 vStar D₀
      let P := backgroundRegion (-vStar) (bgWidth (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0)) (-vStar) (2 * R - vStar) vGamma)
        (bgEpsilon (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0))) (stripS (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0))
      ∀ q ∈ P,
        bgEta (-Λ) (hawkingMass Λ D (barO r0 vStar Ω0) (barPull r0 vStar r0)) (barPull r0 vStar r0) q ≤ bgDelta (barPull r0 vStar r0) q ∧
        bgDelta (barPull r0 vStar r0) q ≤ 200 * q.2 * |q.1| / (-vStar) ^ 2) :
    let D := barD r0 vStar D₀
    let gamma := renormLapse D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let theta := renormDvPhi D (barPull r0 vStar r0) (barPull r0 vStar φ0Dev)
    let b := stripB (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let s := stripS (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let a0 := (barO r0 vStar Ω0) ((-vStar), 0)
    let P := backgroundRegion (-vStar) (bgWidth (-Λ) a0 (-vStar) (2 * R - vStar) vGamma) (bgEpsilon (-Λ) a0) s
    ∀ q ∈ P,
      (|q.1| / 2 ≤ (barPull r0 vStar r0) q ∧ (barPull r0 vStar r0) q ≤ |q.1|) ∧
      (1 / 2 ≤ |partialU D (barPull r0 vStar r0) q| ∧ |partialU D (barPull r0 vStar r0) q| ≤ 1) ∧
      (Real.log (gamma q / gamma (q.1, 0)) ≤ 20000 * (-Λ) * |(-vStar)| * a0 * q.2 ∧
        20000 * (-Λ) * |(-vStar)| * a0 * q.2 ≤ 1 / 2) ∧
      (gamma (q.1, 0) ≤ gamma q ∧ gamma q ≤ Real.exp (1 / 2) * gamma (q.1, 0)) ∧
      (∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D (barPull r0 vStar r0) (q.1, v)) ≤
        10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0) := by
  obtain ⟨hE, hm, hs, hreg, hin, hout, hm0⟩ :=
    bg_model_context_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE
  have hout' : ∀ v ∈ Icc 0 (2 * R - vStar),
      barPull r0 vStar r0 (-vStar, v) = (v - -vStar) / 2 := by
    simpa only [sub_neg_eq_add] using hout
  simp only [hE] at hgammaEdge A1 A2 BP_BG_eta_le_delta ⊢
  exact bg_geometry_on_strip hΛ (neg_neg_iff_pos.mpr hvStar.1)
    (by linarith [hvStar.2]) hs hreg hin hout' hm0 vGamma hvGamma hgammaEdge A1 A2 BP_BG_eta_le_delta

/-- Graph node BP-BG#improve-A1: full source
conclusion for the actual common bar-gauge background. All intrinsic strip
hypotheses are derived from complete model predecessors. -/
theorem bpBg_improve_A1_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    (BP_BG_geometry_improve_A2 :     let D := barD r0 vStar D₀
    let gamma := renormLapse D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let theta := renormDvPhi D (barPull r0 vStar r0) (barPull r0 vStar φ0Dev)
    let b := stripB (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let s := stripS (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let a0 := (barO r0 vStar Ω0) ((-vStar), 0)
    let P := backgroundRegion (-vStar) (bgWidth (-Λ) a0 (-vStar) (2 * R - vStar) vGamma) (bgEpsilon (-Λ) a0) s
    ∀ q ∈ P,
      (|q.1| / 2 ≤ (barPull r0 vStar r0) q ∧ (barPull r0 vStar r0) q ≤ |q.1|) ∧
      (1 / 2 ≤ |partialU D (barPull r0 vStar r0) q| ∧ |partialU D (barPull r0 vStar r0) q| ≤ 1) ∧
      (Real.log (gamma q / gamma (q.1, 0)) ≤ 20000 * (-Λ) * |(-vStar)| * a0 * q.2 ∧
        20000 * (-Λ) * |(-vStar)| * a0 * q.2 ≤ 1 / 2) ∧
      (gamma (q.1, 0) ≤ gamma q ∧ gamma q ≤ Real.exp (1 / 2) * gamma (q.1, 0)) ∧
      (∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D (barPull r0 vStar r0) (q.1, v)) ≤
        10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0)) :
    let D := barD r0 vStar D₀
    let b := stripB (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let s := stripS (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let a0 := (barO r0 vStar Ω0) ((-vStar), 0)
    let P := backgroundRegion (-vStar) (bgWidth (-Λ) a0 (-vStar) (2 * R - vStar) vGamma) (bgEpsilon (-Λ) a0) s
    ∀ q ∈ P,
      (|b q - b (q.1, 0)| ≤ 10000 * (-Λ) * a0 * |(-vStar)| * q.2 + 16000000 * (-Λ) * a0 * q.2 * s q.1) ∧
      (10000 * (-Λ) * a0 * |(-vStar)| * q.2 + 16000000 * (-Λ) * a0 * q.2 * s q.1 ≤ Real.log 2) ∧
      Real.exp (-b (q.1, 0)) / 4 ≤ partialV D (barPull r0 vStar r0) q ∧ partialV D (barPull r0 vStar r0) q ≤ Real.exp (-b (q.1, 0)) := by
  obtain ⟨hE, hm, hs, hreg, hin, hout, hm0⟩ :=
    bg_model_context_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE
  have hout' : ∀ v ∈ Icc 0 (2 * R - vStar),
      barPull r0 vStar r0 (-vStar, v) = (v - -vStar) / 2 := by
    simpa only [sub_neg_eq_add] using hout
  simp only [hE] at BP_BG_geometry_improve_A2 ⊢
  exact bg_improve_a1_on_strip_of_inputs hΛ (neg_neg_iff_pos.mpr hvStar.1)
    (by linarith [hvStar.2]) hs hreg hin hout' hm0 vGamma hvGamma BP_BG_geometry_improve_A2

/-- Graph node BP-BG#bg4-energy-bound: full source
conclusion for the actual common bar-gauge background. All intrinsic strip
hypotheses are derived from complete model predecessors. -/
theorem bpBg_bg4_energy_bound_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    (BP_BG_geometry_improve_A2 :     let D := barD r0 vStar D₀
    let gamma := renormLapse D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let theta := renormDvPhi D (barPull r0 vStar r0) (barPull r0 vStar φ0Dev)
    let b := stripB (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let s := stripS (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let a0 := (barO r0 vStar Ω0) ((-vStar), 0)
    let P := backgroundRegion (-vStar) (bgWidth (-Λ) a0 (-vStar) (2 * R - vStar) vGamma) (bgEpsilon (-Λ) a0) s
    ∀ q ∈ P,
      (|q.1| / 2 ≤ (barPull r0 vStar r0) q ∧ (barPull r0 vStar r0) q ≤ |q.1|) ∧
      (1 / 2 ≤ |partialU D (barPull r0 vStar r0) q| ∧ |partialU D (barPull r0 vStar r0) q| ≤ 1) ∧
      (Real.log (gamma q / gamma (q.1, 0)) ≤ 20000 * (-Λ) * |(-vStar)| * a0 * q.2 ∧
        20000 * (-Λ) * |(-vStar)| * a0 * q.2 ≤ 1 / 2) ∧
      (gamma (q.1, 0) ≤ gamma q ∧ gamma q ≤ Real.exp (1 / 2) * gamma (q.1, 0)) ∧
      (∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D (barPull r0 vStar r0) (q.1, v)) ≤
        10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0)) :
    let D := barD r0 vStar D₀
    let gamma := renormLapse D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let s := stripS (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let P := backgroundRegion (-vStar) (bgWidth (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0)) (-vStar) (2 * R - vStar) vGamma)
      (bgEpsilon (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0))) s
    ∀ q ∈ P,
      |q.1| * (gamma (q.1, 0))⁻¹ * (partialU D (barPull r0 vStar φ0Dev) q) ^ 2 ≤ -partialU D (hawkingMass Λ D (barO r0 vStar Ω0) (barPull r0 vStar r0)) q ∧
      IntervalIntegrable ({t : ℝ | (t, q.2) ∈ P}.indicator
        (fun t => |t| * (gamma (t, 0))⁻¹ * (partialU D (barPull r0 vStar φ0Dev) (t, q.2)) ^ 2)) volume q.1 0 ∧
      (∫ t in q.1..0, {t : ℝ | (t, q.2) ∈ P}.indicator
        (fun t => |t| * (gamma (t, 0))⁻¹ * (partialU D (barPull r0 vStar φ0Dev) (t, q.2)) ^ 2) t) ≤ 50 * (-Λ) * q.1 ^ 2 := by
  obtain ⟨hE, hm, hs, hreg, hin, hout, hm0⟩ :=
    bg_model_context_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE
  have hout' : ∀ v ∈ Icc 0 (2 * R - vStar),
      barPull r0 vStar r0 (-vStar, v) = (v - -vStar) / 2 := by
    simpa only [sub_neg_eq_add] using hout
  simp only [hE] at BP_BG_geometry_improve_A2 ⊢
  exact bg4_on_strip_of_inputs hΛ (neg_neg_iff_pos.mpr hvStar.1)
    (by linarith [hvStar.2]) hs hreg hin hout' hm0 vGamma hvGamma BP_BG_geometry_improve_A2

end CriticalCollapse.BpChainA
