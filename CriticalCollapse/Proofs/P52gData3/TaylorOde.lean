module

public import CriticalCollapse.Proofs.P52gData3.JetAlgebra
public import CriticalCollapse.Proofs.P52gData3.RadiusData

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- Graph node P52G-DATAR (P52-GAPS L.156–157): all within-domain
jets of the first Taylor derivatives have the appropriate integer powers of
`eps^w`. The global smoothness used here is proved for polynomials. -/
theorem EdgeCoefficients.firstDerivative_jets {k : ℕ} {ε w C_H x : ℝ}
    (d : EdgeCoefficients k ε w C_H) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hx1 : x ∈ Icc 0 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 ≤ w) (hCH : 0 ≤ C_H) (n : ℕ) :
    |iteratedDerivWithin n (deriv (Ode.taylorPoly k d.logLapse)) s x| ≤
        ((k + 1) * C_H) * (ε ^ w) ^ (n + 1) ∧
    |iteratedDerivWithin n (deriv (Ode.taylorPoly k d.scalar)) s x| ≤
        ((k + 1) * C_H) * (ε ^ w) ^ (n + 1) := by
  have hpow (m : ℕ) : ε ^ ((m : ℝ) * w) = (ε ^ w) ^ m := by
    rw [mul_comm (m : ℝ) w, Real.rpow_mul hε.le, Real.rpow_natCast]
  have hh := d.iteratedDerivative_bounds (m := n + 1) (by omega) hε hε1 hw hCH hx1
  have he (c : ℕ → ℝ) :
      iteratedDerivWithin n (deriv (Ode.taylorPoly k c)) s x =
        iteratedDeriv (n + 1) (Ode.taylorPoly k c) x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs
      (((Ode.contDiff_deriv_taylorPoly k c).of_le (by simp)).contDiffAt) hx,
      iteratedDeriv_succ']
  rw [he, he]
  simpa only [hpow] using hh

/-- Graph node P52G-DATAR (P52-GAPS L.157): Leibniz gives the
coefficient bound `L² 2^n (eps^w)^(n+2)` for the n-th derivative of the
squared scalar Taylor derivative. -/
theorem EdgeCoefficients.squareDerivative_jets {k : ℕ} {ε w C_H x : ℝ}
    (d : EdgeCoefficients k ε w C_H) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hx1 : x ∈ Icc 0 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hw : 0 ≤ w) (hCH : 0 ≤ C_H) (n : ℕ) :
    |iteratedDerivWithin n (fun V => (deriv (Ode.taylorPoly k d.scalar) V) ^ 2) s x| ≤
      (((k + 1) * C_H) ^ 2 * 2 ^ n) * (ε ^ w) ^ (n + 2) := by
  let f := deriv (Ode.taylorPoly k d.scalar)
  let L : ℝ := (k + 1) * C_H
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hf : ContDiffOn ℝ n f s := ((Ode.contDiff_deriv_taylorPoly k d.scalar).of_le (by simp)).contDiffOn
  have he : (fun V => (deriv (Ode.taylorPoly k d.scalar) V) ^ 2) = f * f := by
    funext V
    simp only [Pi.mul_apply, f, pow_two]
  rw [he, iteratedDerivWithin_mul (f := f) (g := f) hx hs (hf x hx) (hf x hx)]
  have hh := datar_leibniz_weight (n := n) (u := 1) (v := 1)
    (Real.rpow_nonneg hε.le w) (fun i => iteratedDerivWithin i f s x)
    (fun i => iteratedDerivWithin i f s x) (fun _ => L) (fun _ => L)
    (fun _ _ => hL) (fun _ _ => hL)
    (fun i _ => (d.firstDerivative_jets hs hx hx1 hε hε1 hw hCH i).2)
    (fun i _ => (d.firstDerivative_jets hs hx hx1 hε hε1 hw hCH i).2)
  have hc : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * L * L) = L ^ 2 * 2 ^ n := by
    have hchoose : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    calc
      _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * L ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hchoose]; ring
  simpa only [hc, show n + 1 + 1 = n + 2 by omega] using hh

end CriticalCollapse.P52gData
