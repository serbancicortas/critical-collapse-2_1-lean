module

public import CriticalCollapse.Proofs.O2Chain.Transport

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-D2 (RR-O2 §8.3(i)): the full damped boundary
monomial has the required V gain for every n>=4. The matching endpoint
is used with its comparison constant, which is fixed before all points. -/
theorem o2D2_boundaryMonomial (N loss K : ℝ) (hN : 4 ≤ N) (hK : 0 < K)
    (hloss : 0 ≤ loss)
    (hsmall : loss ≤ (2 - (1 - 1 / (2 * N)) * (1 - 1 / (2 * N) + 1)) / 10) :
    let q := 1 - 1 / (2 * N)
    let β := 2 - q * (q + 1)
    let A := q ^ 2 + 5 * q / 2 + 1 + loss
    ∀ a x y : ℝ, 0 < a → 0 < x → x ≤ 1 → 0 < y → y ≤ 1 →
      K * y ^ (1 / β) ≤ a →
      a ^ (-A) * x ^ (-(2 * q + 9 / 2)) * y ^ (4 * N - 2) ≤
        K ^ (-A) * y * x ^ (-(10 : ℝ)) := by
  intro q β A a x y ha hx hx1 hy hy1 hmatch
  have hN0 : 0 < N := by linarith
  have hq : 0 ≤ q := by
    have hh : 1 / (2 * N) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    dsimp [q]
    linarith
  have hq1 : q ≤ 1 := by dsimp [q]; linarith [one_div_pos.mpr (by positivity : 0 < 2 * N)]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hβ : 0 < β := (o2D2_boundaryExponent N hN).1
  have hmargin : 1 ≤ 4 * N - 2 - A / β := by
    have hh := o2D2_boundaryExponent_margin N loss hN hsmall
    change 29 / 10 ≤ 4 * N - 2 - A / β at hh
    linarith
  have haPow : a ^ (-A) ≤ K ^ (-A) * y ^ (-A / β) := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (mul_pos hK (Real.rpow_pos_of_pos hy _)) hmatch (neg_nonpos.mpr hA)
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hxPow : x ^ (-(2 * q + 9 / 2)) ≤ x ^ (-(10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have hyPow : y ^ (4 * N - 2 - A / β) ≤ y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hy hy1 hmargin
  calc
    _ ≤ (K ^ (-A) * y ^ (-A / β)) * x ^ (-(2 * q + 9 / 2)) * y ^ (4 * N - 2) := by
      gcongr
    _ = K ^ (-A) * y ^ (4 * N - 2 - A / β) * x ^ (-(2 * q + 9 / 2)) := by
      rw [show 4 * N - 2 - A / β = -A / β + (4 * N - 2) by ring, Real.rpow_add hy]
      ring
    _ ≤ _ := by gcongr

/-- Graph node O2-D2 (RR-O2 §8.3(i)): quantitative damping of the
actual boundary datum from the radius and outgoing-radius ratio estimates.
The uniform constant precedes the endpoint, epsilon, datum and both ratios.
This discharges the analytic boundary estimate, not its full source-domain
application from RR-63-DC2-CONS and RR-64-B-W. -/
theorem o2D2_boundaryDamping (N loss K H B : ℝ)
    (hN : 4 ≤ N) (hK : 0 < K) (hH : 0 ≤ H) (hB : 0 ≤ B) (hloss : 0 ≤ loss)
    (hsmall : loss ≤ (2 - (1 - 1 / (2 * N)) * (1 - 1 / (2 * N) + 1)) / 10) :
    let q := 1 - 1 / (2 * N)
    let β := 2 - q * (q + 1)
    let A := q ^ 2 + 5 * q / 2 + 1 + loss
    ∃ C > 0, ∀ a x y ε R d z : ℝ,
      0 < a → 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → 0 ≤ ε →
      K * y ^ (1 / β) ≤ a → 0 ≤ d →
      R ≤ H * (a / x) → d ≤ H * y ^ (2 * N - 1) / x ^ (q + 2) →
      |z| ≤ B * ε * a ^ (-(A + 1 / 2)) →
      Real.sqrt R * d ^ 2 * |z| ≤ C * ε * y * x ^ (-(10 : ℝ)) := by
  intro q β A
  let C0 := Real.sqrt H * H ^ 2 * B * K ^ (-A)
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  refine ⟨C0 + 1, by positivity, ?_⟩
  intro a x y ε R d z ha hx hx1 hy hy1 hε hmatch hd hR hdb hz
  have hroot : Real.sqrt (H * (a / x)) =
      Real.sqrt H * a ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_mul hH, Real.sqrt_eq_rpow (a / x), Real.div_rpow ha.le hx.le,
      Real.rpow_neg hx.le, div_eq_mul_inv, mul_assoc]
  have hmono := o2D2_boundaryMonomial N loss K hN hK hloss hsmall a x y ha hx hx1 hy hy1 hmatch
  have haEq : a ^ (1 / 2 : ℝ) * a ^ (-(A + 1 / 2)) = a ^ (-A) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  have hxEq : x ^ (-(1 / 2 : ℝ)) / (x ^ (q + 2)) ^ 2 = x ^ (-(2 * q + 9 / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
    congr 1
    ring
  have hyEq : (y ^ (2 * N - 1)) ^ 2 = y ^ (4 * N - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    ring
  calc
    _ ≤ Real.sqrt (H * (a / x)) * (H * y ^ (2 * N - 1) / x ^ (q + 2)) ^ 2 *
        (B * ε * a ^ (-(A + 1 / 2))) := by gcongr
    _ = (Real.sqrt H * H ^ 2 * B) * ε *
        (a ^ (-A) * x ^ (-(2 * q + 9 / 2)) * y ^ (4 * N - 2)) := by
      rw [hroot, div_pow, mul_pow, hyEq]
      calc
        _ = (Real.sqrt H * H ^ 2 * B) * ε *
          ((a ^ (1 / 2 : ℝ) * a ^ (-(A + 1 / 2))) *
            (x ^ (-(1 / 2 : ℝ)) / (x ^ (q + 2)) ^ 2) * y ^ (4 * N - 2)) := by ring
        _ = _ := by rw [haEq, hxEq]
    _ ≤ (Real.sqrt H * H ^ 2 * B) * ε * (K ^ (-A) * y * x ^ (-(10 : ℝ))) := by
      gcongr
    _ = C0 * ε * y * x ^ (-(10 : ℝ)) := by dsimp [C0]; ring
    _ ≤ _ := by gcongr; linarith

end CriticalCollapse.O2Chain
