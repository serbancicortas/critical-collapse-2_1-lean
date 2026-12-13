module

public import CriticalCollapse.Proofs.P52gData3.JetAlgebra
public import CriticalCollapse.Proofs.P52gData3.RadiusData

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- Graph node P52G-DATAR (P52-GAPS L.157): quantitative induction for the
commuted radius ODE. The two low-order bounds are the conclusions of the
uniform ODE estimate, not additional assumptions in the node export. -/
theorem datar_radius_jets {s : Set ℝ} {k : ℕ} {q a b : ℝ → ℝ} {ε t L D : ℝ}
    (hs : UniqueDiffOn ℝ s) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hq : ContDiffOn ℝ (k + 1 : ℕ) q s)
    (ha : ContDiffOn ℝ (k - 1 : ℕ) a s) (hb : ContDiffOn ℝ (k - 1 : ℕ) b s)
    (heq : EqOn (derivWithin (derivWithin q s) s) (a * derivWithin q s - b * q) s)
    (haj : ∀ i ≤ k - 1, ∀ x ∈ s, |iteratedDerivWithin i a s x| ≤ L * t ^ (i + 1))
    (hbj : ∀ i ≤ k - 1, ∀ x ∈ s,
      |iteratedDerivWithin i b s x| ≤ (L ^ 2 * 2 ^ i) * t ^ (i + 2))
    (hq0 : ∀ x ∈ s, |q x| ≤ 2 * ε)
    (hq1 : ∀ x ∈ s, |derivWithin q s x| ≤ D * ε * t) :
    ∀ x ∈ s, ∀ j ≤ k + 1,
      |iteratedDerivWithin j q s x| ≤ radiusJetConstant L D j * ε * t ^ j := by
  intro x hx j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases j with _ | _ | n
    · simpa only [iteratedDerivWithin_zero, radiusJetConstant, pow_zero, mul_one] using hq0 x hx
    · simpa only [Nat.zero_add, iteratedDerivWithin_one, radiusJetConstant, pow_one] using hq1 x hx
    have hn : n ≤ k - 1 := by omega
    have hc := datar_commuted_radius (n := n) hs hx
      (hq.of_le (by exact_mod_cast (show n + 2 ≤ k + 1 by omega)))
      (ha.of_le (by exact_mod_cast hn)) (hb.of_le (by exact_mod_cast hn)) heq
    rw [hc]
    have hf := datar_leibniz_weight (n := n) (u := 1) (v := 1) ht
      (fun i => iteratedDerivWithin i a s x)
      (fun i => iteratedDerivWithin (i + 1) q s x)
      (fun _ => L) (fun i => radiusJetConstant L D (i + 1) * ε)
      (fun _ _ => hL)
      (fun i _ => mul_nonneg (radiusJetConstant_nonneg hL hD _) hε)
      (fun i hi => haj i (hi.trans hn) x hx)
      (fun i hi => ih (i + 1) (by omega) (by omega))
    have hg := datar_leibniz_weight (n := n) (u := 2) (v := 0) ht
      (fun i => iteratedDerivWithin i b s x)
      (fun i => iteratedDerivWithin i q s x)
      (fun i => L ^ 2 * 2 ^ i) (fun i => radiusJetConstant L D i * ε)
      (fun _ _ => by positivity)
      (fun i _ => mul_nonneg (radiusJetConstant_nonneg hL hD _) hε)
      (fun i hi => hbj i (hi.trans hn) x hx)
      (fun i hi => by simpa only [Nat.add_zero] using ih i (by omega) (by omega))
    have hshift : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        iteratedDerivWithin i a s x * iteratedDerivWithin (n + 1 - i) q s x) =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        iteratedDerivWithin i a s x * iteratedDerivWithin (n - i + 1) q s x := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin := Finset.mem_range.mp hi
      rw [show n + 1 - i = n - i + 1 by omega]
    rw [hshift]
    apply (abs_sub _ _).trans ((add_le_add hf hg).trans ?_)
    simp only [Nat.add_zero] at *
    rw [radiusJetConstant]
    have he : (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * L * (radiusJetConstant L D (n - i + 1) * ε)) +
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (L ^ 2 * 2 ^ i) * (radiusJetConstant L D (n - i) * ε)) =
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          (L * radiusJetConstant L D (n + 1 - i) +
          (L ^ 2 * 2 ^ i) * radiusJetConstant L D (n - i))) * ε := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hin := Finset.mem_range.mp hi
      rw [show n + 1 - i = n - i + 1 by omega]
      ring
    rw [show n + 1 + 1 = n + 2 by omega, ← add_mul, he]

end CriticalCollapse.P52gData
