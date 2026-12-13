module

public import CriticalCollapse.Proofs.B0x287.ClassA

@[expose] public section

namespace CriticalCollapse.B0x287

open Set Filter Topology B0 DoubleNull Geom GtMisc
open scoped ContDiff

/-- Graph node B0-CLASS-a#a5-C3-on-all-D: the
full B0-GAUGE conclusion already contains classical C3/C4/C3 regularity on the
entire model domain, including its centre. This direct route needs no new gluing premise. -/
theorem b0ClassA5_of_inputs {n : ℕ} {uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hB0GAUGE :
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Ψ := gaugePsi n uIn r
    let Vin := b0VGamma n uIn
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V0)) (Icc Vin V0) (F '' Icc Vin V0) ∧
    (∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar)) ∧
    (0 < vStar ∧ vStar < 2 * rIn ∧
      Ψ '' b0P n uIn Vflat = D ∧
      Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
      Ψ '' gammaP n uIn = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
    (ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine)) ) :
    let D := gaugeD (gaugeF uIn r Vflat / 2) (gaugeF uIn r 0)
    ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
    ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
    ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D := by
  exact ⟨hB0GAUGE.2.2.2.1, hB0GAUGE.2.2.2.2.1, hB0GAUGE.2.2.2.2.2.1⟩

/-- Graph node B0-CLASS-a: assemble all five
regularity clauses from the four open step conclusions, stated directly in the
source order. Every use of C-infinity is within the indicated source domain. -/
theorem b0ClassA_of_inputs {Λ uIn rIn vStar : ℝ} {f fi : ℝ → ℝ}
    {Ωp rp φp Ωm rm φm : ℝ × ℝ → ℝ} {φ0 : ℝ → ℝ}
    (hB0CLASSa1 : ContDiffOn ℝ ∞ Ωp (b0D uIn) ∧
      ContDiffOn ℝ ∞ rp (b0D uIn) ∧ ContDiffOn ℝ ∞ φp (b0D uIn))
    (hB0CLASSa2 :
      (∀ k : ℕ, 1 ≤ k → IsIncrDiffeoOn k f fi (Ico uIn 0) (Ico 0 vStar)) ∧
      (fun p : ℝ × ℝ => (f p.1, f p.2)) '' b0D uIn = modelPast vStar ∧
      ContDiffOn ℝ ∞ Ωm (modelPast vStar) ∧
      ContDiffOn ℝ ∞ rm (modelPast vStar) ∧ ContDiffOn ℝ ∞ φm (modelPast vStar) ∧
      ∀ ρ1 : ℝ, 0 ≤ ρ1 → ρ1 < vStar / 2 → ContDiffOn ℝ ∞ φ0 (Icc 0 ρ1))
    (hB0CLASSa4 : ∀ (φd : ℝ → ℝ), ContDiffOn ℝ 3 φd (Icc 0 rIn) →
      EqOn φd φ0 (Icc 0 (vStar / 2)) →
      ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn φd D' Ω' r' φ' →
        ∀ s : ℝ, (s,s) ∈ D' → s < vStar →
          pastBox rIn (s,s) ⊆ D' ∧ pastBox rIn (s,s) ⊆ modelPast vStar ∧
          modelPast vStar ⊆ gaugeD rIn vStar ∧
          EqOn (fieldTuple Ω' r' φ') (fieldTuple Ωm rm φm) (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ Ω' (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ r' (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ φ' (pastBox rIn (s,s)))
    (hB0CLASSa5 : ContDiffOn ℝ 3 Ωm (gaugeD rIn vStar) ∧
      ContDiffOn ℝ 4 rm (gaugeD rIn vStar) ∧ ContDiffOn ℝ 3 φm (gaugeD rIn vStar)) :
    (ContDiffOn ℝ ∞ Ωp (b0D uIn) ∧ ContDiffOn ℝ ∞ rp (b0D uIn) ∧
      ContDiffOn ℝ ∞ φp (b0D uIn)) ∧
    (ContDiffOn ℝ ∞ Ωm (modelPast vStar) ∧ ContDiffOn ℝ ∞ rm (modelPast vStar) ∧
      ContDiffOn ℝ ∞ φm (modelPast vStar)) ∧
    (∀ ρ1 : ℝ, 0 ≤ ρ1 → ρ1 < vStar / 2 → ContDiffOn ℝ ∞ φ0 (Icc 0 ρ1)) ∧
    (∀ (φd : ℝ → ℝ), ContDiffOn ℝ 3 φd (Icc 0 rIn) →
      EqOn φd φ0 (Icc 0 (vStar / 2)) →
      ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn φd D' Ω' r' φ' →
        ∀ s : ℝ, (s,s) ∈ D' → s < vStar →
          pastBox rIn (s,s) ⊆ D' ∧ pastBox rIn (s,s) ⊆ modelPast vStar ∧
          modelPast vStar ⊆ gaugeD rIn vStar ∧
          EqOn (fieldTuple Ω' r' φ') (fieldTuple Ωm rm φm) (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ Ω' (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ r' (pastBox rIn (s,s)) ∧
          ContDiffOn ℝ ∞ φ' (pastBox rIn (s,s))) ∧
    (ContDiffOn ℝ 3 Ωm (gaugeD rIn vStar) ∧ ContDiffOn ℝ 4 rm (gaugeD rIn vStar) ∧
      ContDiffOn ℝ 3 φm (gaugeD rIn vStar)) := by
  exact ⟨hB0CLASSa1, ⟨hB0CLASSa2.2.2.1, hB0CLASSa2.2.2.2.1, hB0CLASSa2.2.2.2.2.1⟩,
    hB0CLASSa2.2.2.2.2.2, hB0CLASSa4, hB0CLASSa5⟩

end CriticalCollapse.B0x287
