module

public import CriticalCollapse.Proofs.P51x289.Background
public import CriticalCollapse.Proofs.P51x289.LocalLimit

@[expose] public section
namespace CriticalCollapse.P51x289
open Set

/-- The actual family of auxiliary solutions of Definition 5.1,
main-2026-12-04.tex L1948–1967 and L2168. This carrier records the source
fields, equations and characteristic data, with no quantitative result
bundled into it. It allows the half-open background collar H0 rather than
requiring a fixed global negative-width rectangle. -/
structure ExteriorAuxiliaryFamily {k n : ℕ} {Λ κ C_H uIn : ℝ}
    (B : ExteriorBackground k n Λ κ C_H uIn) (V₀ : ℝ) where
  lapse : ℝ → ℝ × ℝ → ℝ
  radius : ℝ → ℝ × ℝ → ℝ
  scalar : ℝ → ℝ × ℝ → ℝ
  solution : ∀ ε : ℝ, 0 < ε → ε < -uIn →
    IsDoubleNullSolution k Λ (exteriorAux uIn ε V₀) (lapse ε) (radius ε) (scalar ε)
  radius_pos : ∀ ε : ℝ, 0 < ε → ε < -uIn →
    ∀ p ∈ exteriorAux uIn ε V₀, 0 < radius ε p
  incoming : ∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ u ∈ Icc uIn (-ε),
    lapse ε (u,0) = B.lapse (u,0) ∧ radius ε (u,0) = B.radius (u,0) ∧ scalar ε (u,0) = B.scalar (u,0)
  outgoing_scalar : ∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ V ∈ Icc 0 V₀,
    scalar ε (-ε,V) = ∑ j ∈ Finset.range (k+1),
      V^j/(Nat.factorial j:ℝ)*((partialV B.domain)^[j] B.scalar) (-ε,0)
  outgoing_lapse : ∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ V ∈ Icc 0 V₀,
    Real.log (lapse ε (-ε,V)) = ∑ j ∈ Finset.range (k+1),
      V^j/(Nat.factorial j:ℝ)*((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (-ε,0)
  outgoing_radius : ∀ ε : ℝ, 0 < ε → ε < -uIn → ∀ V ∈ Icc 0 V₀,
    partialV (exteriorAux uIn ε V₀) (partialV (exteriorAux uIn ε V₀) (radius ε)) (-ε,V) =
      partialV (exteriorAux uIn ε V₀) (fun p => Real.log (lapse ε p)) (-ε,V)*
        partialV (exteriorAux uIn ε V₀) (radius ε) (-ε,V) -
      radius ε (-ε,V)*(partialV (exteriorAux uIn ε V₀) (scalar ε) (-ε,V))^2
  radius_initial_jet : ∀ ε : ℝ, 0 < ε → ε < -uIn →
    partialV (exteriorAux uIn ε V₀) (radius ε) (-ε,0) = partialV B.domain B.radius (-ε,0)

end CriticalCollapse.P51x289
