module

public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.BpChainA.BackgroundRegion

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory B0x287 Bpx292 BpChainA FrontierBP

set_option autoImplicit false

def BP_BG_bg4_energy_bound : Prop :=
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
    let s := barS Λ r₀ vStar D₀ Ω₀ r₀
    let a₀ := Ω (u₀, 0)
    let eps₅ := bgEpsilon L a₀
    ∀ vΓ : ℝ, 0 < vΓ →
      (∀ v ∈ Icc 0 (min vΓ v₁), γ (u₀, v) ≤ 2 * γ (u₀, 0)) →
      let v₀ := bgWidth L a₀ u₀ v₁ vΓ
      let b := barB Λ r₀ vStar D₀ Ω₀ r₀
      let θ := barTheta r₀ vStar D₀ r₀ (gaugeScalar n uIn V₀ rb φb)
      let P := backgroundRegion u₀ v₀ eps₅ s
      (∀ q ∈ P,
        (|q.1| / 2 ≤ r q ∧ r q ≤ |q.1|) ∧
        (1 / 2 ≤ |partialU E r q| ∧ |partialU E r q| ≤ 1) ∧
        (Real.log (γ q / γ (q.1, 0)) ≤ 20000 * L * |u₀| * a₀ * q.2 ∧
          20000 * L * |u₀| * a₀ * q.2 ≤ 1 / 2) ∧
        (γ (q.1, 0) ≤ γ q ∧ γ q ≤ Real.exp (1 / 2) * γ (q.1, 0)) ∧
        (∫ v in 0..q.2, θ (q.1, v) ^ 2 * partialV E r (q.1, v)) ≤
          10000 * L * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * γ (q.1, 0)) →
      (∀ q ∈ P, |b q - b (q.1, 0)| ≤ Real.log 2 ∧
        Real.exp (-b (q.1, 0)) / 4 ≤ partialV E r q ∧
        partialV E r q ≤ Real.exp (-b (q.1, 0))) →
      (∀ q ∈ P, bgEta L (hawkingMass Λ E Ω r) r q ≤ bgDelta r q ∧
        bgDelta r q ≤ 200 * q.2 * |q.1| / u₀ ^ 2) →
      let φ := barPull r₀ vStar (gaugeScalar n uIn V₀ rb φb)
      let m := hawkingMass Λ E Ω r
      ∀ q ∈ P,
        let slice := {t : ℝ | (t, q.2) ∈ P}
        OrdConnected slice →
        let energy := fun t : ℝ => |t| * (γ (t, 0))⁻¹ * (partialU E φ (t, q.2)) ^ 2
        energy q.1 ≤ -partialU E m q ∧
        (∀ t ∈ Icc q.1 0, t ∈ slice → m q - m (t, q.2) ≤ L * r q ^ 2) ∧
        L * r q ^ 2 ≤ L * q.1 ^ 2 ∧
        IntervalIntegrable (slice.indicator energy) volume q.1 0 ∧
        (∫ t in q.1..0, slice.indicator energy t) ≤ 50 * L * q.1 ^ 2

end CriticalCollapse.Skel
