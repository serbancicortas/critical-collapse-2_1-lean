module

public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.BpChainA.LocalRegion

@[expose] public section

namespace CriticalCollapse.Skel

open Set MeasureTheory B0x287 Bpx292 BpChainA FrontierBP

set_option autoImplicit false

def BP_BG_improve_A1 : Prop :=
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
      ∀ U V : ℝ,
      let P := localBackgroundRegion u₀ v₀ eps₅ s U V
      (∀ q ∈ P,
        (|q.1| / 2 ≤ r q ∧ r q ≤ |q.1|) ∧
        (1 / 2 ≤ |partialU E r q| ∧ |partialU E r q| ≤ 1) ∧
        (Real.log (γ q / γ (q.1, 0)) ≤ 20000 * L * |u₀| * a₀ * q.2 ∧
          20000 * L * |u₀| * a₀ * q.2 ≤ 1 / 2) ∧
        (γ (q.1, 0) ≤ γ q ∧ γ q ≤ Real.exp (1 / 2) * γ (q.1, 0)) ∧
        (∫ v in 0..q.2, θ (q.1, v) ^ 2 * partialV E r (q.1, v)) ≤
          10000 * L * q.2 * |q.1| * Real.exp (-b (q.1, 0)) * γ (q.1, 0)) →
      ∀ q ∈ P, q.2 * s q.1 ≤ eps₅ * Real.sqrt q.2 →
        let bound := 10000 * L * a₀ * |u₀| * q.2 + 16000000 * L * a₀ * q.2 * s q.1
        |b q - b (q.1, 0)| ≤ bound ∧ bound ≤ Real.log 2 ∧
        partialV E r q = (1 / 2) * Real.exp (-b q) ∧
        Real.exp (-b (q.1, 0)) / 4 ≤ partialV E r q ∧
        partialV E r q ≤ Real.exp (-b (q.1, 0))

end CriticalCollapse.Skel
