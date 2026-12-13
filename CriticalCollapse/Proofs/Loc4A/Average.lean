module

public import CriticalCollapse.Proofs.FlaCm3.Local

/-!
# LOC4-A: arcsine averages on the closed centre triangle

Source: L.59–60, L.82–86, L.241–246.
The carriers, within-domain derivatives, and max seminorms are the landed FL-A
carriers. The time identity is asserted at orders admitting one derivative.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set intervalIntegral

/-- Graph node LOC4-A: the time derivative commutes with the
arcsine average, including the boundary of the closed triangle. -/
theorem loc4A_tCommutation {F : ℝ → ℝ} {t₀ δ : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) (hm : 1 ≤ m) :
    EqOn (flatDt (flatTriangle t₀ δ) (fun p => flatA F p.2 p.1))
      (fun p => flatA (derivWithin F (Icc t₀ (t₀ + δ))) p.2 p.1)
      (flatTriangle t₀ δ) := by
  intro p hp
  have h := flACm3_word_formula hδ hF [false] (by simpa using hm) p hp
  simpa only [flatWordDerivative, List.count_cons_of_ne (by decide : false ≠ true),
    List.count_nil, pow_zero, one_mul, List.length_cons, List.length_nil,
    Nat.zero_add, iteratedDerivWithin_one, flatA] using h

/-- Graph node LOC4-A: local C^m regularity, the mixed
derivative formula, every order-j sup bound, and time commutation. All derivatives
are taken within the source interval or the closed centre triangle. -/
theorem loc4A {F : ℝ → ℝ} {t₀ δ : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hF : ContDiffOn ℝ m F (Icc t₀ (t₀ + δ))) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ => flatA F p.2 p.1) (flatTriangle t₀ δ) ∧
    (∀ a b : ℕ, a + b ≤ m → ∀ p ∈ flatTriangle t₀ δ,
      ((flatDρ (flatTriangle t₀ δ))^[a]
        ((flatDt (flatTriangle t₀ δ))^[b] (fun q => flatA F q.2 q.1))) p =
      (1 / π) * ∫ s in (-1 : ℝ)..1,
        s ^ a * iteratedDerivWithin (a + b) F (Icc t₀ (t₀ + δ)) (p.2 + p.1 * s) *
          (1 - s ^ 2) ^ (-(1 / 2 : ℝ))) ∧
    (∀ j : ℕ, j ≤ m → flatOrderSemi t₀ δ j (fun p => flatA F p.2 p.1) ≤
      flatIntervalOrderSemi t₀ δ j F) ∧
    (1 ≤ m → EqOn (flatDt (flatTriangle t₀ δ) (fun p => flatA F p.2 p.1))
      (fun p => flatA (derivWithin F (Icc t₀ (t₀ + δ))) p.2 p.1)
      (flatTriangle t₀ δ)) := by
  exact ⟨flACm3_contDiffOn hδ hF, flACm3_mixed_formula hδ hF,
    (flA_localCm hδ hF).2.2.1, loc4A_tCommutation hδ hF⟩

end CriticalCollapse.Flat
