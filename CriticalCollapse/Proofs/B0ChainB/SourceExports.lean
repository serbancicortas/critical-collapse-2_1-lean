module

public import CriticalCollapse.Proofs.B0ChainB.CompleteSource

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 Elem P51x289 DoubleNull
open scoped ContDiff

/-- Graph node B0-EXTPOS:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0Extpos_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      (∀ p ∈ regionExt uIn V₀,
              kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V₀) r p ∧
              0 < kappaLN n (b0c n) Λ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  have hTargets := hAll V₀ ⟨hV₀,le_rfl⟩
  exact hTargets.1

/-- Graph node B0-RPOS:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0Rpos_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ((∀ p ∈ b0P n uIn V₀ \ B0x287.gammaP n uIn, 0 < r p) ∧
            ∀ p ∈ regionExt uIn V₀,
              r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  have hTargets := hAll V₀ ⟨hV₀,le_rfl⟩
  exact hTargets.2.1

/-- Graph node B0-GAUGE#F-f-diffeo:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0GaugeFf_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      (let F := gaugeF uIn r
            let f := gaugef n uIn r
            let Vin := b0VGamma n uIn
            ContDiffOn ℝ 4 F (Icc Vin V₀) ∧
            (∀ V ∈ Icc Vin V₀,
              derivWithin F (Icc Vin V₀) V = 2 * partialV (b0P n uIn V₀) r (uIn, V) ∧
                0 < derivWithin F (Icc Vin V₀) V) ∧
            F Vin = 0 ∧
            (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
            (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
            derivWithin f (Ico uIn 0) uIn = 1 ∧
            Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
            Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  have hTargets := hAll V₀ ⟨hV₀,le_rfl⟩
  exact hTargets.2.2.1

/-- Graph node B0-GAUGE#Psi-image:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0GaugePsiImage_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V₀,
      (let F := gaugeF uIn r
            let f := gaugef n uIn r
            let Ψ := gaugePsi n uIn r
            let vStar := F 0
            let rIn := F Vflat / 2
            let D := gaugeD rIn vStar
            Ψ '' b0P n uIn Vflat = D ∧
            Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
            Ψ '' B0x287.gammaP n uIn = centerLine ∩ D ∧
            Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar,vStar)) ∧
            Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
            (fun V => (vStar,F V)) '' Icc 0 Vflat =
              {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  intro Vflat hVflat
  have hTargets := hAll Vflat hVflat
  exact hTargets.2.2.2.1

/-- Graph node B0-GAUGE#model-fields:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0GaugeModelFields_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V₀,
      (let rIn := gaugeF uIn r Vflat / 2
              let D := gaugeD rIn (gaugeF uIn r 0)
              ContDiffOn ℝ 3 (gaugeLapse n uIn V₀ Ω r) D ∧
              ContDiffOn ℝ 4 (gaugeRadius n uIn V₀ r) D ∧
              ContDiffOn ℝ 3 (gaugeScalar n uIn V₀ r φ) D ∧
              (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V₀ r (0, v) = v / 2) ∧
              ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V₀ r p ∧
                (gaugeRadius n uIn V₀ r p = 0 ↔ p ∈ centerLine)) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  intro Vflat hVflat
  have hTargets := hAll Vflat hVflat
  exact hTargets.2.2.2.2.1

/-- Graph node B0-GAUGE:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0Gauge_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V₀,
      (let F := gaugeF uIn r
            let f := gaugef n uIn r
            let Ψ := gaugePsi n uIn r
            let Vin := b0VGamma n uIn
            let vStar := F 0
            let rIn := F Vflat / 2
            let D := gaugeD rIn vStar
            (IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V₀)) (Icc Vin V₀) (F '' Icc Vin V₀) ∧ F Vin = 0) ∧
            ((∀ k : ℕ, 1 ≤ k →
              IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar)) ∧
              (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
              derivWithin f (Ico uIn 0) uIn = 1 ∧
              Tendsto f (𝓝[<] 0) (𝓝 vStar) ∧
              Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop) ∧
            (0 < vStar ∧ vStar < 2 * rIn ∧
              Ψ '' b0P n uIn Vflat = D ∧
              Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
              Ψ '' B0x287.gammaP n uIn = centerLine ∩ D ∧
              Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
              Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
              (fun V => (vStar, F V)) '' Icc 0 Vflat =
                {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
            (ContDiffOn ℝ 3 (gaugeLapse n uIn V₀ Ω r) D ∧
              ContDiffOn ℝ 4 (gaugeRadius n uIn V₀ r) D ∧
              ContDiffOn ℝ 3 (gaugeScalar n uIn V₀ r φ) D ∧
              (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V₀ r (0, v) = v / 2) ∧
              ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V₀ r p ∧
                (gaugeRadius n uIn V₀ r p = 0 ↔ p ∈ centerLine))) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  intro Vflat hVflat
  have hTargets := hAll Vflat hVflat
  exact hTargets.2.2.2.2.2.1

/-- Graph node B0-DATA:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0Data_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V₀,
      (let rIn := gaugeF uIn r Vflat / 2
            let rBg := gaugeF uIn r V₀ / 2
            (∀ ρ ∈ Icc 0 rIn,
              initialScalar n uIn V₀ r φ ρ =
                φ (uIn,Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V₀) (2 * ρ))) ∧
            ContDiffOn ℝ 3 (initialScalar n uIn V₀ r φ) (Icc 0 rIn) ∧
            ContDiffOn ℝ 3 (initialScalar n uIn V₀ r φ) (Icc 0 rBg) ∧
            (Vflat < V₀ → rIn < rBg) ∧
            derivWithin (initialScalar n uIn V₀ r φ) (Icc 0 rIn) 0 = b0c n / |uIn|) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  intro Vflat hVflat
  have hTargets := hAll Vflat hVflat
  exact hTargets.2.2.2.2.2.2.1

/-- Graph node B0-DEV:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0Dev_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V₀,
      (let rIn := gaugeF uIn r Vflat / 2
            let D := gaugeD rIn (gaugeF uIn r 0)
            IsDevelopment 3 Λ rIn (initialScalar n uIn V₀ r φ) D
              (gaugeLapse n uIn V₀ Ω r) (gaugeRadius n uIn V₀ r) (gaugeScalar n uIn V₀ r φ)) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  intro Vflat hVflat
  have hTargets := hAll Vflat hVflat
  exact hTargets.2.2.2.2.2.2.2.1

/-- Graph node B0-BLOWUP:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0Blowup_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      (let f := gaugef n uIn r
            let fi := Function.invFunOn f (Ico uIn 0)
            let vStar := gaugeF uIn r 0
            (∀ s ∈ Ico 0 vStar,
              gaugeScalar n uIn V₀ r φ (s,s) = -b0c n * Real.log (-fi s)) ∧
            Tendsto (fun s => gaugeScalar n uIn V₀ r φ (s,s)) (𝓝[<] vStar) atTop) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  have hTargets := hAll V₀ ⟨hV₀,le_rfl⟩
  exact hTargets.2.2.2.2.2.2.2.2.1

/-- Graph node B0-MAX:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0Max_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V₀,
      (let rIn := gaugeF uIn r Vflat / 2
            let D := gaugeD rIn (gaugeF uIn r 0)
            ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
              IsDevelopment 3 Λ rIn (initialScalar n uIn V₀ r φ) D' Ω' r' φ' → D ⊆ D' →
              EqOn (gaugeLapse n uIn V₀ Ω r) Ω' D →
              EqOn (gaugeRadius n uIn V₀ r) r' D →
              EqOn (gaugeScalar n uIn V₀ r φ) φ' D → D' = D) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  intro Vflat hVflat
  have hTargets := hAll Vflat hVflat
  exact hTargets.2.2.2.2.2.2.2.2.2.1

/-- Graph node B0-ALLMAX:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0Allmax_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      ∀ Vflat ∈ Ioc 0 V₀,
      (let rIn := gaugeF uIn r Vflat / 2
            let D := gaugeD rIn (gaugeF uIn r 0)
            ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
              IsMaximalDevelopment 3 Λ rIn (initialScalar n uIn V₀ r φ) D' Ω' r' φ' →
              D' = D ∧ EqOn Ω' (gaugeLapse n uIn V₀ Ω r) D ∧
              EqOn r' (gaugeRadius n uIn V₀ r) D ∧ EqOn φ' (gaugeScalar n uIn V₀ r φ) D) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  intro Vflat hVflat
  have hTargets := hAll Vflat hVflat
  exact hTargets.2.2.2.2.2.2.2.2.2.2.1

/-- Graph node B0-CLASS-a#a1-paper-gauge-smoothness:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0ClassA1_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      (ContDiffOn ℝ ∞ (paperLapse n Ω) (b0D uIn) ∧
            ContDiffOn ℝ ∞ (fun p => r (toUV n p)) (b0D uIn) ∧
            ContDiffOn ℝ ∞ (fun p => φ (toUV n p)) (b0D uIn)) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  have hTargets := hAll V₀ ⟨hV₀,le_rfl⟩
  exact hTargets.2.2.2.2.2.2.2.2.2.2.2.1

/-- Graph node B0-CLASS-a#a2-gauge-change:
full source conclusion for the actual selected global fields. The complete
source construction and every predecessor are supplied internally, with
parameter-only cutoffs before the cone and all fields. -/
theorem b0ClassA2_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
      (let I := Ico uIn 0
            let f := gaugef n uIn r
            let fi := Function.invFunOn f I
            let vStar := gaugeF uIn r 0
            let rm := fun p : ℝ × ℝ => r (toUV n (fi p.1,fi p.2))
            let φm := fun p : ℝ × ℝ => φ (toUV n (fi p.1,fi p.2))
            let Ωm := fun p : ℝ × ℝ => paperLapse n Ω (fi p.1,fi p.2) /
              (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
            (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f fi I (Ico 0 vStar)) ∧
            (fun q : ℝ × ℝ => (f q.1,f q.2)) '' b0D uIn = modelPast vStar ∧
            EqOn (gaugeLapse n uIn V₀ Ω r) Ωm (modelPast vStar) ∧
            EqOn (gaugeRadius n uIn V₀ r) rm (modelPast vStar) ∧
            EqOn (gaugeScalar n uIn V₀ r φ) φm (modelPast vStar) ∧
            ContDiffOn ℝ ∞ (gaugeLapse n uIn V₀ Ω r) (modelPast vStar) ∧
            ContDiffOn ℝ ∞ (gaugeRadius n uIn V₀ r) (modelPast vStar) ∧
            ContDiffOn ℝ ∞ (gaugeScalar n uIn V₀ r φ) (modelPast vStar) ∧
            (∀ ρ ∈ Ico 0 (vStar / 2),
              initialScalar n uIn V₀ r φ ρ = gaugeScalar n uIn V₀ r φ (0,2 * ρ)) ∧
            ∀ ρ1 : ℝ, 0 ≤ ρ1 → ρ1 < vStar / 2 →
              ContDiffOn ℝ ∞ (initialScalar n uIn V₀ r φ) (Icc 0 ρ1)) := by
  obtain ⟨U,Vstar,hU,hVstar,hSource⟩ := b0Chain_source n hn Λ hΛ
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  obtain ⟨Ω,r,φ,hSOL,hAll⟩ := hSource uIn V₀ hu huIn hV₀ hV
  refine ⟨Ω,r,φ,hSOL,?_⟩
  have hTargets := hAll V₀ ⟨hV₀,le_rfl⟩
  exact hTargets.2.2.2.2.2.2.2.2.2.2.2.2.1

end CriticalCollapse.B0ChainB
