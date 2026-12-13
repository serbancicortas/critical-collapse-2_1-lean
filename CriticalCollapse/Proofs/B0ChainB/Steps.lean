module

public import CriticalCollapse.Proofs.B0ChainB.Chain

@[expose] public section

namespace CriticalCollapse.B0ChainB

open Set Filter Topology B0 B0x287 DoubleNull Elem
open scoped ContDiff

section
variable {n : ℕ} {Λ κ uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
variable
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))


include hn hΛ huIn hVflat hB0SOL hB0EXTPOS

/-- Graph node B0-GAUGE#Psi-image: all
six source clauses with F/f constructed internally on the selected fields. -/
theorem b0GaugePsiImage_fromSolution_of_inputs :
    let F := gaugeF uIn r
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
      {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)} :=
  (b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS).2.2.1.2.2

/-- Graph node B0-GAUGE#model-fields: all
source regularity, cone and RC clauses with the image and RPOS predecessors
constructed internally from the same background. -/
theorem b0GaugeModelFields_fromSolution_of_inputs :
    let rIn := gaugeF uIn r Vflat / 2
      let D := gaugeD rIn (gaugeF uIn r 0)
      ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine) :=
  (b0Gauge_fromSolution_of_inputs hn hΛ huIn hVflat hB0SOL hB0EXTPOS).2.2.2

end

/-- Graph node B0-CLASS-a#a1-paper-gauge-smoothness: the full RII-SM finite-order
smoothness conclusion on the actual closed-edge domain gives C-infinity there. -/
theorem b0ClassA1_of_inputs {uIn : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hRIISM : ∀ k : ℕ, ContDiffOn ℝ k Ω2 (b0D uIn) ∧
      ContDiffOn ℝ k r (b0D uIn) ∧ ContDiffOn ℝ k φ (b0D uIn)) :
    ContDiffOn ℝ ∞ Ω2 (b0D uIn) ∧ ContDiffOn ℝ ∞ r (b0D uIn) ∧
      ContDiffOn ℝ ∞ φ (b0D uIn) :=
  B0x287.b0ClassA1_of_inputs hRIISM

end CriticalCollapse.B0ChainB
