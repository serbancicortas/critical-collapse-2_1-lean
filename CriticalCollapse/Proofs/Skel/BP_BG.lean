module

public import CriticalCollapse.Proofs.FrontierS1.EtaLeDelta

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0x287 B0ChainB Bpx292 BpChainA DoubleNull FrontierBP

set_option autoImplicit false

/-- BP-BG (BRANCH-POSITIVE §2.6), on the bar-gauge image of the fixed
order-three B0 development at the chosen finite-cone cutoff. -/
def BP_BG : Prop :=
  ∀ {n : ℕ}, 4 ≤ n → ∀ {Λ : ℝ}, Λ < 0 →
  ∀ {κ C C_I uIn V₀ : ℝ}, uIn < 0 → ∀ {Ωb rb φb : ℝ × ℝ → ℝ},
    IsB0Background n Λ κ C C_I uIn V₀ Ωb rb φb →
    ∀ {Vflat : ℝ}, Vflat ∈ Ioc 0 V₀ →
    let R := gaugeF uIn rb Vflat / 2
    let vStar := gaugeF uIn rb 0
    let D₀ := gaugeD R vStar
    let Ω₀ := gaugeLapse n uIn V₀ Ωb rb
    let r₀ := gaugeRadius n uIn V₀ rb
    let E := barD r₀ vStar D₀
    let u₀ := -vStar
    let v₁ := 2 * R - vStar
    let Ω := barO r₀ vStar Ω₀
    let r := barPull r₀ vStar r₀
    let L := |Λ|
    let γ := barG r₀ vStar D₀ Ω₀ r₀
    let b := barB Λ r₀ vStar D₀ Ω₀ r₀
    let s := barS Λ r₀ vStar D₀ Ω₀ r₀
    let a₀ := Ω (u₀, 0)
    let eps₅ := bgEpsilon L a₀
    ∀ vΓ : ℝ, 0 < vΓ →
      (∀ v ∈ Icc 0 (min vΓ v₁), γ (u₀, v) ≤ 2 * γ (u₀, 0)) →
      let v₀ := bgWidth L a₀ u₀ v₁ vΓ
      let P := backgroundRegion u₀ v₀ eps₅ s
      let φ := barPull r₀ vStar (gaugeScalar n uIn V₀ rb φb)
      let θ := barTheta r₀ vStar D₀ r₀ (gaugeScalar n uIn V₀ rb φb)
      let m := hawkingMass Λ E Ω r
      ∀ q ∈ P,
        ((|q.1| / 2 ≤ r q ∧ r q ≤ |q.1|) ∧
          (1 / 2 ≤ |partialU E r q| ∧ |partialU E r q| ≤ 1) ∧
          |b q - b (q.1, 0)| ≤ Real.log 2 ∧
          Real.exp (-b (q.1, 0)) / 4 ≤ partialV E r q ∧
          partialV E r q ≤ Real.exp (-b (q.1, 0))) ∧
        (bgEta L m r q ≤ bgDelta r q ∧ bgDelta r q ≤ 200 * q.2 * |q.1| / u₀ ^ 2) ∧
        (γ (q.1, 0) ≤ γ q ∧ γ q ≤ Real.exp (1 / 2) * γ (q.1, 0)) ∧
        ((∫ v in (0 : ℝ)..q.2, θ (q.1, v) ^ 2 * partialV E r (q.1, v)) ≤
            10000 * L * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * γ (q.1, 0) ∧
          (∫ v in (0 : ℝ)..q.2, θ (q.1, v) ^ 2) ≤ 40000 * L * q.2 * |q.1| * γ (q.1, 0)) ∧
        (∫ u in q.1..0, {u' : ℝ | (u', q.2) ∈ P}.indicator
          (fun u' => |u'| * (γ (u', 0))⁻¹ * (partialU E φ (u', q.2)) ^ 2) u) ≤ 50 * L * q.1 ^ 2

end CriticalCollapse.Skel
