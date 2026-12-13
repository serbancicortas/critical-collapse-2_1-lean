module

public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section

namespace CriticalCollapse.Skel

open Set B0 B0x287 Elem

set_option autoImplicit false

/-- The zero-edge lapse difference with the exact corner logarithm cancellation. -/
def RM61_omega : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (Λ : ℝ), Λ < 0 →
    let c := b0c n
    let α := b0alpha n
    ∀ Cbg > 0, ∀ CBD > 0,
    ∃ Cω > 0, ∀ η ∈ Ioc 0 ((2 - α) / 2),
    ∃ Cη > 0, ∃ U > 0, U ≤ 1 ∧ ∃ E > 0, E ≤ 1 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := b0P n uIn V₀
      IsDoubleNullSolution 3 Λ D Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) →
    ∀ ε ∈ Ioo (0 : ℝ) (min E (eps1 uIn)),
      let b := uEps ε
      let I := Icc uIn b
      ∀ (Dε : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        IsDoubleNullSolution 3 Λ Dε Ωε rε φε →
        (∀ u ∈ I, (u, 0) ∈ D ∩ Dε) →
        (∀ u ∈ I,
          abs (r (u, 0) - |u| / 2) ≤ Cbg * |u|^(c^2 + 2) ∧
          |partialU D r (u, 0) + 1 / 2| ≤ Cbg * |u|^(c^2 + 1) ∧
          abs (partialU D φ (u, 0) - c / |u|) ≤ Cbg * |u|^(1 - α)) →
        (∀ u ∈ I, |Gt36.bondiGammabar Dε rε (u, 0) - Gt36.bondiGammabar D r (u, 0)| ≤
          CBD * ε * |u|^(2 - η)) →
        (∀ u ∈ I, |partialU Dε φε (u, 0) - (1 - ε) * partialU D φ (u, 0)| ≤
          CBD * ε * |u|^(1 - α - η)) →
        rε (b, 0) = r (b, 0) →
        Ωε (b, 0) = |b|^(-ε * c^2 * (2 - ε)) * Ω (b, 0) →
        ∀ u ∈ I,
          let a := ε * c^2 * (2 - ε)
          let bound := Cω * ε * (1 + Real.log (1 / |u|))
          |Real.log (Ωε (u, 0)) - Real.log (Ω (u, 0))| ≤ bound ∧
          bound ≤ Cη * ε * |u|^(-η) ∧
          a * Real.log |b| + a * Real.log (|u| / |b|) = a * Real.log |u|

end CriticalCollapse.Skel
