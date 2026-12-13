module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
namespace CriticalCollapse.Cond

/-- Each sharper pointwise weight is bounded by the corresponding frozen weight with the common loss. -/
theorem frozenPointwise_weight_le
    {u v R d l e X : ℝ}
    (hv : 0 < v) (hu₀ : 0 < u) (hu₁ : u ≤ 1) (hX₁ : 1 ≤ X)
    (hXdiv : X = u/v) (hl : 0 ≤ l) (hr : 0 ≤ R) :
    let L := X^l*u^(-l)
    let Z := u^(d-(1/2 : ℝ)) * v^(-d-(1/2 : ℝ))
    min (R^2*X^(d+l)) (R*u) ≤ L*min (R^2*X^d) (R*u) ∧
    min (R^3*X^(d+l)) (R^2*u) ≤ L*min (R^3*X^d) (R^2*u) ∧
    R*X^(d+1+l) ≤ L*(R*X^(d+1)) ∧
    R*X^(d+l) ≤ L*(R*X^d) ∧
    u^(1-l) ≤ L*u ∧
    min (R*u^(e-l)) (min (R^3*(Z*X^l)) (R^2*(Z*X^l)*v)) ≤
      L*min (R*u^e) (min (R^3*u^(d-(1/2 : ℝ))*v^(-d-(1/2 : ℝ)))
        (R^2*u^(d-(1/2 : ℝ))*v^(-d+(1/2 : ℝ)))) ∧
    min (u^(e-l)) (min (R^2*(Z*X^l)) (R*(Z*X^l)*v)) ≤
      L*min (u^e) (min (R^2*u^(d-(1/2 : ℝ))*v^(-d-(1/2 : ℝ)))
        (R*u^(d-(1/2 : ℝ))*v^(-d+(1/2 : ℝ)))) ∧
    R^2*(Z*X^l) ≤ L*(R^2*u^(d-(1/2 : ℝ))*v^(-d-(1/2 : ℝ))) ∧
    R*(Z*X^l) ≤ L*(R*u^(d-(1/2 : ℝ))*v^(-d-(1/2 : ℝ))) ∧
    R*X^(d+l)/v ≤ L*(R*u^d*v^(-d-1)) := by
  intro L Z
  have hX₀ : 0 < X := zero_lt_one.trans_le hX₁
  have hXL : 1 ≤ X^l := Real.one_le_rpow hX₁ hl
  have hUL : 1 ≤ u^(-l) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu₀ hu₁ (neg_nonpos.mpr hl)
  have hL : L = X^l*u^(-l) := rfl
  have hlX : X^l ≤ L := by rw [hL]; exact le_mul_of_one_le_right (by positivity) hUL
  have hlU : u^(-l) ≤ L := by rw [hL]; exact le_mul_of_one_le_left (by positivity) hXL
  have hl₀ : 1 ≤ L := hXL.trans hlX
  have hZV : Z * v = u^(d-(1/2 : ℝ)) * v^(-d+(1/2 : ℝ)) := by
    dsimp [Z]
    calc
      _ = u^(d-(1/2 : ℝ)) * (v^(-d-(1/2 : ℝ)) * v^(1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hv]; congr 2 <;> ring
  have hxpow : X^(d+l) = X^d*X^l := Real.rpow_add hX₀ _ _
  have hpull : u^d * v^(-d-1) = X^d / v := by
    rw [hXdiv, Real.div_rpow hu₀.le hv.le, show -d-1 = -d + (-1) by ring,
      Real.rpow_add hv, Real.rpow_neg hv.le, Real.rpow_neg hv.le, Real.rpow_one]
    ring
  have lossX {x : ℝ} (hx : 0 ≤ x) : x * X^l ≤ L*x := by
    rw [mul_comm x]
    exact mul_le_mul_of_nonneg_right hlX hx
  have lossU {x : ℝ} (hx : 0 ≤ x) : x * u^(-l) ≤ L*x := by
    rw [mul_comm x]
    exact mul_le_mul_of_nonneg_right hlU hx
  have lossOne {x : ℝ} (hx : 0 ≤ x) : x ≤ L*x :=
    le_mul_of_one_le_left hx hl₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxpow, ← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
    exact min_le_min (lossX (by positivity)) (lossOne (by positivity))
  · rw [hxpow, ← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
    exact min_le_min (lossX (by positivity)) (lossOne (by positivity))
  · rw [Real.rpow_add hX₀, ← mul_assoc]
    exact lossX (by positivity)
  · rw [hxpow, ← mul_assoc]
    exact lossX (by positivity)
  · rw [sub_eq_add_neg, Real.rpow_add hu₀, Real.rpow_one]
    exact lossU hu₀.le
  · rw [show u^(e-l) = u^e*u^(-l) by rw [sub_eq_add_neg, Real.rpow_add hu₀],
      ← mul_assoc, mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
    apply min_le_min (lossU (by positivity))
    apply min_le_min
    · rw [← mul_assoc]
      convert lossX (x := R^3*Z) (by positivity) using 1 <;> dsimp [Z] <;> ring
    · have heq : R^2 * (Z*v) = R^2*u^(d-(1/2 : ℝ))*v^(-d+(1/2 : ℝ)) := by
        rw [hZV, mul_assoc]
      rw [← heq]
      convert lossX (x := R^2*(Z*v)) (by positivity) using 1 <;> ring
  · rw [sub_eq_add_neg, Real.rpow_add hu₀, mul_min_of_nonneg _ _ (by positivity),
      mul_min_of_nonneg _ _ (by positivity)]
    apply min_le_min (lossU (by positivity))
    apply min_le_min
    · convert lossX (x := R^2*Z) (by positivity) using 1 <;> dsimp [Z] <;> ring
    · have heq : R * (Z*v) = R*u^(d-(1/2 : ℝ))*v^(-d+(1/2 : ℝ)) := by
        rw [hZV, mul_assoc]
      rw [← heq]
      convert lossX (x := R*(Z*v)) (by positivity) using 1 <;> ring
  · convert lossX (x := R^2*Z) (by positivity) using 1 <;> dsimp [Z] <;> ring
  · convert lossX (x := R*Z) (by positivity) using 1 <;> dsimp [Z] <;> ring
  · rw [mul_assoc R, hpull, hxpow]
    convert lossX (x := R*(X^d/v)) (by positivity) using 1 <;> ring

/-- The scalar weight in the audited Bondi interface in real-power form. -/
theorem frozenBondi_scalar_weight {u v C : ℝ} (hu : 0 < u) (hv : 0 < v) (k : ℕ) :
    C / (Real.sqrt u * Real.sqrt v * v^k) =
      C * (u^(-(1/2) : ℝ) * v^(-(1/2 + (k : ℝ)))) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast v k, mul_assoc,
    ← Real.rpow_add hv]
  simp only [div_eq_mul_inv, mul_inv_rev, Real.rpow_neg hu.le, Real.rpow_neg hv.le]
  ring

/-- The corresponding weight for a radial derivative of the Bondi null vector. -/
theorem frozenBondi_null_weight {u v C : ℝ} (hu : 0 < u) (hv : 0 < v) (k : ℕ) (t : ℝ) :
    C / u^k * (u/v)^t = C * (u^(-(k : ℝ) + t) * v^(-t)) := by
  rw [Real.div_rpow hu.le hv.le, Real.rpow_add hu, Real.rpow_neg hu.le, Real.rpow_neg hv.le,
    Real.rpow_natCast]
  simp only [div_eq_mul_inv]
  ring

end CriticalCollapse.Cond
