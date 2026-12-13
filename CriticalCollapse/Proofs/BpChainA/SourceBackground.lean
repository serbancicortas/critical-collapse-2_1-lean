module

public import CriticalCollapse.Proofs.BpChainA.ClosedSteps
public import CriticalCollapse.Proofs.BpChainA.Corner
public import CriticalCollapse.Proofs.BpChainA.Background

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2 Bpx292

/-- Graph node BP-BG: all BG0-BG4 clauses
for the actual common bar-gauge background after the localized bootstrap.
Every BP-BG step is proved internally; only the full background predecessors
and the source corner-width choice remain as inputs. -/
theorem bpBg_source_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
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
    let gamma := renormLapse D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let theta := renormDvPhi D (barPull r0 vStar r0) (barPull r0 vStar φ0Dev)
    let b := stripB (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let s := stripS (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let P := backgroundRegion (-vStar) (bgWidth (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0)) (-vStar) (2 * R - vStar) vGamma)
      (bgEpsilon (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0))) s
    ∀ q ∈ P,
      ((|q.1| / 2 ≤ (barPull r0 vStar r0) q ∧ (barPull r0 vStar r0) q ≤ |q.1|) ∧
        (1 / 2 ≤ |partialU D (barPull r0 vStar r0) q| ∧ |partialU D (barPull r0 vStar r0) q| ≤ 1) ∧
        |b q - b (q.1, 0)| ≤ Real.log 2 ∧
        Real.exp (-b (q.1, 0)) / 4 ≤ partialV D (barPull r0 vStar r0) q ∧ partialV D (barPull r0 vStar r0) q ≤ Real.exp (-b (q.1, 0))) ∧
      (bgEta (-Λ) (hawkingMass Λ D (barO r0 vStar Ω0) (barPull r0 vStar r0)) (barPull r0 vStar r0) q ≤ bgDelta (barPull r0 vStar r0) q ∧ bgDelta (barPull r0 vStar r0) q ≤ 200 * q.2 * |q.1| / (-vStar) ^ 2) ∧
      (gamma (q.1, 0) ≤ gamma q ∧ gamma q ≤ Real.exp (1 / 2) * gamma (q.1, 0)) ∧
      (((∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D (barPull r0 vStar r0) (q.1, v)) ≤
          10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0)) ∧
        (∫ v in 0..q.2, theta (q.1, v) ^ 2) ≤ 40000 * (-Λ) * q.2 * |q.1| * gamma (q.1, 0)) ∧
      (∫ t in q.1..0, {t : ℝ | (t, q.2) ∈ P}.indicator
        (fun t => |t| * (gamma (t, 0))⁻¹ * (partialU D (barPull r0 vStar φ0Dev) (t, q.2)) ^ 2) t) ≤ 50 * (-Λ) * q.1 ^ 2 := by
  obtain ⟨hE, hm, hs, hreg, hin, hout, hm0⟩ :=
    bg_model_context_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE
  have hout' : ∀ v ∈ Icc 0 (2 * R - vStar),
      barPull r0 vStar r0 (-vStar, v) = (v - -vStar) / 2 := by
    simpa only [sub_neg_eq_add] using hout
  have hInit := bpBg_initial_closed_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE vGamma hvGamma hgammaEdge
  have hEta := bpBg_eta_closed_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE vGamma hvGamma hgammaEdge
  have hGeo := bpBg_geometry_closed_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE vGamma hvGamma hgammaEdge
  unfold barBackgroundRegion Bpx292.barS Bpx292.barG at hEta
  simp only [hE] at hInit hEta hGeo ⊢
  apply bpBg_of_inputs hΛ (neg_neg_iff_pos.mpr hvStar.1)
    (by linarith [hvStar.2]) hs hreg hin hout' hm0 vGamma hvGamma
    R φ₀ D₀ Ω0 r0 φ0Dev B0_ALLMAX hInit.2.2
  · dsimp only
    unfold stripS
    simpa only [neg_sq] using hEta
  · exact hGeo


/-- Graph node BP-BG, constants and source conclusion: choose the positive corner width from the fixed background,
then the prescribed positive epsilon and outgoing width, and prove every
BG0-BG4 clause. All choices precede any perturbation parameter. -/
theorem bpBg_choose_constants_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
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

 :
    ∃ vGamma : ℝ, 0 < vGamma ∧
      (∀ v ∈ Icc 0 (min vGamma (2 * R - vStar)),
        barG r0 vStar D₀ Ω0 r0 (-vStar, v) ≤ 2 * barG r0 vStar D₀ Ω0 r0 (-vStar, 0)) ∧
      0 < bgEpsilon (-Λ) (barO r0 vStar Ω0 (-vStar, 0)) ∧
      0 < bgWidth (-Λ) (barO r0 vStar Ω0 (-vStar, 0)) (-vStar) (2 * R - vStar) vGamma ∧
    (    let D := barD r0 vStar D₀
    let gamma := renormLapse D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let theta := renormDvPhi D (barPull r0 vStar r0) (barPull r0 vStar φ0Dev)
    let b := stripB (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let s := stripS (-Λ) (-vStar) D (barO r0 vStar Ω0) (barPull r0 vStar r0)
    let P := backgroundRegion (-vStar) (bgWidth (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0)) (-vStar) (2 * R - vStar) vGamma)
      (bgEpsilon (-Λ) ((barO r0 vStar Ω0) ((-vStar), 0))) s
    ∀ q ∈ P,
      ((|q.1| / 2 ≤ (barPull r0 vStar r0) q ∧ (barPull r0 vStar r0) q ≤ |q.1|) ∧
        (1 / 2 ≤ |partialU D (barPull r0 vStar r0) q| ∧ |partialU D (barPull r0 vStar r0) q| ≤ 1) ∧
        |b q - b (q.1, 0)| ≤ Real.log 2 ∧
        Real.exp (-b (q.1, 0)) / 4 ≤ partialV D (barPull r0 vStar r0) q ∧ partialV D (barPull r0 vStar r0) q ≤ Real.exp (-b (q.1, 0))) ∧
      (bgEta (-Λ) (hawkingMass Λ D (barO r0 vStar Ω0) (barPull r0 vStar r0)) (barPull r0 vStar r0) q ≤ bgDelta (barPull r0 vStar r0) q ∧ bgDelta (barPull r0 vStar r0) q ≤ 200 * q.2 * |q.1| / (-vStar) ^ 2) ∧
      (gamma (q.1, 0) ≤ gamma q ∧ gamma q ≤ Real.exp (1 / 2) * gamma (q.1, 0)) ∧
      (((∫ v in 0..q.2, theta (q.1, v) ^ 2 * partialV D (barPull r0 vStar r0) (q.1, v)) ≤
          10000 * (-Λ) * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * gamma (q.1, 0)) ∧
        (∫ v in 0..q.2, theta (q.1, v) ^ 2) ≤ 40000 * (-Λ) * q.2 * |q.1| * gamma (q.1, 0)) ∧
      (∫ t in q.1..0, {t : ℝ | (t, q.2) ∈ P}.indicator
        (fun t => |t| * (gamma (t, 0))⁻¹ * (partialU D (barPull r0 vStar φ0Dev) (t, q.2)) ^ 2) t) ≤ 50 * (-Λ) * q.1 ^ 2) := by
  obtain ⟨hE, hm, hs, hreg, hin, hout, hm0⟩ :=
    bg_model_context_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE
  obtain ⟨vGamma, hvGamma, hEdge⟩ := bg_corner_width
    (neg_neg_iff_pos.mpr hvStar.1) (by linarith [hvStar.2]) hs hreg
  have hEdgeModel : ∀ v ∈ Icc 0 (min vGamma (2 * R - vStar)),
      barG r0 vStar D₀ Ω0 r0 (-vStar, v) ≤ 2 * barG r0 vStar D₀ Ω0 r0 (-vStar, 0) := by
    simpa only [Bpx292.barG, hE] using hEdge
  have ha0 := hs.2.2.2.2.2.1 (-vStar, 0)
    (show (-vStar, (0 : ℝ)) ∈ Ico (-vStar) 0 ×ˢ Icc 0 (2 * R - vStar) from
      ⟨⟨le_rfl, neg_neg_iff_pos.mpr hvStar.1⟩, le_rfl, by linarith [hvStar.2]⟩)
  exact ⟨vGamma, hvGamma, hEdgeModel, bgEpsilon_pos (neg_pos.mpr hΛ) ha0,
    (bgWidth_bounds (neg_pos.mpr hΛ) ha0 (neg_neg_iff_pos.mpr hvStar.1)
      (by linarith [hvStar.2]) hvGamma).1,
    bpBg_source_of_inputs hΛ hvStar hd0 hD₀Dom B0_ALLMAX B0_NOTRAP BP_CONE
      vGamma hvGamma hEdgeModel⟩

end CriticalCollapse.BpChainA
