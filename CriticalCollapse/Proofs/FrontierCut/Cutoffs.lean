module

public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.P66ExtA.LiveComparisonCutoff

@[expose] public section

namespace CriticalCollapse.FrontierCut

open Set B0 Elem

/-- Graph node D6-CUTOFFS (COVERING L.18–43), on the once-fixed background.
The inherited eta thresholds and the cone and width thresholds are supplied
by the setup. The radius bound is the B0-BG exterior positivity row. -/
theorem d6Cutoffs (n : ℕ) (_hn : 4 ≤ n) (Λ : ℝ) (_hΛ : Λ < 0)
    (eta : ℝ) (_hEta : 0 < eta) (etaThresholds : Set ℝ)
    (_hEtaSmall : ∀ t ∈ etaThresholds, eta < t)
    (κ CE : ℝ) (hκ : 0 < κ) (hCE : 0 < CE)
    (UX : ℝ → ℝ) (UB0 U3 V5 : ℝ) {uIn0 V0 : ℝ} (huIn0 : uIn0 < 0)
    (_hUX : |uIn0| ≤ UX eta)
    (_hU : |uIn0| ≤ min UB0 (min (1 / 2) ((κ / (4 * CE)) ^ (1 / (2 - b0alpha n)))))
    (_hUF : |uIn0| ≤ (4 / 5) * U3)
    (hV0 : V0 ∈ Ioc 0
      (V5 / max 1 (max 1 (2 * κ * CE) * (2 : ℝ) ^ (-(b0c n ^ 2 + 2)))))
    (Ω r φ : ℝ × ℝ → ℝ)
    (_hBackground : IsDoubleNullSolution 3 Λ (b0P n uIn0 V0) Ω r φ)
    (hr : ∀ p ∈ regionExt uIn0 V0, |p.1| / 2 ≤ r p) :
    let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let V₆ := V0
    let Vsharp := min (κ₁ * V0 / 2) V₆
    let Vflat := Vsharp / 2
    let r₀ := r (uIn0, Vflat)
    let ρstar := fun u : ℝ => r (u, 0)
    let vstar := fun u : ℝ => 2 * ρstar u
    let rIn := fun u : ℝ => r (u, Vflat)
    κ₁ = min 1 (κ / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ∧
    V₆ = V0 ∧ Vsharp = min (κ₁ * V0 / 2) V₆ ∧ Vsharp = κ₁ * V0 / 2 ∧
    Vflat = Vsharp / 2 ∧ Vflat ∈ Ioo 0 V0 ∧ r₀ = r (uIn0, Vflat) ∧ 0 < r₀ ∧
    ∀ u ∈ Ico uIn0 0, ρstar u = r (u, 0) ∧ vstar u = 2 * ρstar u ∧
      rIn u = r (u, Vflat) := by
  intro κ₁ V₆ Vsharp Vflat r₀ ρstar vstar rIn
  obtain ⟨W, T, F, R, ρ, v, rin, rfl, hT, hT', rfl, hF, rfl, hR, _⟩ :=
    P66ExtA.exteriorLiveCutoff_backgroundData (n := n) huIn0 hV0.1 hκ hCE hr
  have he : Vsharp = T := hT.symm
  refine ⟨rfl, rfl, rfl, he.trans hT', rfl, ?_, rfl, ?_, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
  · simpa only [Vflat, he] using hF
  · simpa only [r₀, Vflat, he] using hR

/-- Graph node D6-CUTOFFS (COVERING L.18–43), instantiated with the landed
B0-BG construction. The inherited thresholds are applied after fixing eta,
and the same background is used for every cone at the fixed positive width. -/
theorem d6Cutoffs_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (eta : ℝ) (hEta : 0 < eta) (etaThresholds : Set ℝ)
    (hEtaSmall : ∀ t ∈ etaThresholds, eta < t)
    (UX : ℝ → ℝ) (_hUX : 0 < UX eta) (U3 : ℝ) (_hU3 : 0 < U3) :
    ∃ UB0 V5 κ CE : ℝ, 0 < UB0 ∧ 0 < V5 ∧ 0 < κ ∧ 0 < CE ∧
    let Uκ := min (1 / 2) ((κ / (4 * CE)) ^ (1 / (2 - b0alpha n)))
    let κ₂ := max 1 (2 * κ * CE) * (2 : ℝ) ^ (-(b0c n ^ 2 + 2))
    ∀ uIn0 V0 : ℝ, uIn0 < 0 → |uIn0| ≤ UX eta → |uIn0| ≤ min UB0 Uκ →
      |uIn0| ≤ (4 / 5) * U3 → V0 ∈ Ioc 0 (V5 / max 1 κ₂) →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn0 V0) Ω r φ ∧
      let κ₁ := min 1 (κ / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
      let V₆ := V0
      let Vsharp := min (κ₁ * V0 / 2) V₆
      let Vflat := Vsharp / 2
      let r₀ := r (uIn0, Vflat)
      let ρstar := fun u : ℝ => r (u, 0)
      let vstar := fun u : ℝ => 2 * ρstar u
      let rIn := fun u : ℝ => r (u, Vflat)
      κ₁ = min 1 (κ / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ∧
      V₆ = V0 ∧ Vsharp = min (κ₁ * V0 / 2) V₆ ∧ Vsharp = κ₁ * V0 / 2 ∧
      Vflat = Vsharp / 2 ∧ Vflat ∈ Ioo 0 V0 ∧ r₀ = r (uIn0, Vflat) ∧ 0 < r₀ ∧
      ∀ u ∈ Ico uIn0 0, ρstar u = r (u, 0) ∧ vstar u = 2 * ρstar u ∧
        rIn u = r (u, Vflat) := by
  obtain ⟨UB0, V5, κ, C, CI, hUB0, hV5, hκ, hC, hCI, hBackground⟩ :=
    B0ChainC.b0Bg_source n hn Λ hΛ
  let CE := max C (C * (κ / 2))
  have hCE : 0 < CE := hC.trans_le (le_max_left _ _)
  refine ⟨UB0, V5, κ, CE, hUB0, hV5, hκ, hCE, ?_⟩
  intro Uκ κ₂ uIn0 V0 huIn0 huX hu huF hWidth
  have hV0 : V0 ≤ V5 := hWidth.2.trans
    (div_le_self hV5.le (le_max_left 1 κ₂))
  obtain ⟨Ω, r, φ, hSol, _, _, hPos, _⟩ :=
    hBackground uIn0 V0 (hu.trans (min_le_left _ _)) huIn0 hWidth.1 hV0
  refine ⟨Ω, r, φ, hSol.1, ?_⟩
  exact d6Cutoffs n hn Λ hΛ eta hEta etaThresholds hEtaSmall κ CE hκ hCE UX UB0 U3 V5
    huIn0 huX hu huF hWidth Ω r φ hSol.1
    (fun p hp => (hPos.2 p hp).2.1.trans (hPos.2 p hp).1)

end CriticalCollapse.FrontierCut
