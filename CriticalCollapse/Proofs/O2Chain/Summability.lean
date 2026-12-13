module

public import CriticalCollapse.Proofs.O2Chain.Algebra
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-J2, estimate helper (RR-O2 §3.1–3.2, O2-4): the
printed bracket has a summable `|u|^(1-α-loss)` bound. `x=|u|`, `y=|vC|`;
the two premises are the boundary bounds supplied by O2-BG-CE and O2-RI-L1.
This local inequality is not a replacement for those full predecessors. -/
theorem o2J2_pointwise (x y α loss ε q C δ B : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hloss : 0 ≤ loss)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hC : 0 ≤ C)
    (hδ : |δ| ≤ C * ε * x ^ (2 - α - loss) / y)
    (hB : |B| ≤ C * x ^ (2 - α) / y) :
    |-(q + 2) * (y / x) * (δ - ε * (2 - ε) * B)| ≤
      9 * C * ε * x ^ (1 - α - loss) := by
  have hpow : x ^ (2 - α) ≤ x ^ (2 - α - loss) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have hB' : |B| ≤ C * x ^ (2 - α - loss) / y := by
    calc
      _ ≤ C * x ^ (2 - α) / y := hB
      _ ≤ _ := by gcongr
  have hε2 : ε * (2 - ε) ≤ 2 * ε := by nlinarith
  have h2ε : 0 ≤ 2 - ε := by linarith
  have hdiff : |δ - ε * (2 - ε) * B| ≤
      3 * C * ε * x ^ (2 - α - loss) / y := by
    calc
      _ ≤ |δ| + |ε * (2 - ε) * B| := abs_sub _ _
      _ = |δ| + ε * (2 - ε) * |B| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε * (2 - ε))]
      _ ≤ C * ε * x ^ (2 - α - loss) / y +
          (2 * ε) * (C * x ^ (2 - α - loss) / y) := by
        gcongr
      _ = _ := by ring
  have hpowdiv : x ^ (2 - α - loss) / x = x ^ (1 - α - loss) := by
    calc
      _ = x ^ (2 - α - loss) / x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((2 - α - loss) - 1) := (Real.rpow_sub hx _ _).symm
      _ = _ := by congr 1 <;> ring
  calc
    _ = (q + 2) * (y / x) * |δ - ε * (2 - ε) * B| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ q + 2),
        abs_of_pos (div_pos hy hx)]
    _ ≤ 3 * (y / x) * (3 * C * ε * x ^ (2 - α - loss) / y) := by
      gcongr
      linarith
    _ = 9 * C * ε * (x ^ (2 - α - loss) / x) := by field_simp <;> ring
    _ = _ := by rw [hpowdiv]

/-- Graph node O2-J2, integration helper (RR-O2 §3.4, O2-L2): the exact
integral of the power source on a closed negative ingoing interval. -/
theorem o2J2_powerIntegral {a b β : ℝ} (hab : a ≤ b) (hb : b < 0) (hβ : 0 < β) :
    (∫ t in a..b, |t| ^ (β - 1)) = (|a| ^ β - |b| ^ β) / β := by
  have ha : a < 0 := hab.trans_lt hb
  calc
    _ = ∫ t in a..b, (-t) ^ (β - 1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      dsimp only
      rw [abs_of_neg (ht.2.trans_lt hb)]
    _ = ∫ t in -b..-a, t ^ (β - 1) := intervalIntegral.integral_comp_neg (fun t => t ^ (β - 1))
    _ = _ := by
      rw [integral_rpow (Or.inl (by linarith : -1 < β - 1)),
        sub_add_cancel, abs_of_neg ha, abs_of_neg hb]

/-- Graph node O2-J2, integration helper (RR-O2 §3.4, O2-L2): a positive
power gain makes the bracket integral finite, with its explicit `1/β` constant.
In the source application `β = 2-α-Cθ > 0`. -/
theorem o2J2_integralBound {a b β C ε : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hβ : 0 < β) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ t ∈ Icc a b, |f t| ≤ C * ε * |t| ^ (β - 1)) :
    (∫ t in a..b, |f t|) ≤ C * ε / β * |a| ^ β := by
  have hpcont : ContinuousOn (fun t : ℝ => |t| ^ (β - 1)) (Icc a b) :=
    continuousOn_id.abs.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hb).ne))
  have hpint : IntervalIntegrable (fun t => C * ε * |t| ^ (β - 1)) volume a b :=
    (hpcont.const_mul (C * ε)).intervalIntegrable_of_Icc hab
  calc
    _ ≤ ∫ t in a..b, C * ε * |t| ^ (β - 1) :=
      intervalIntegral.integral_mono_on hab hf.abs hpint hbound
    _ = C * ε * ((|a| ^ β - |b| ^ β) / β) := by
      rw [intervalIntegral.integral_const_mul, o2J2_powerIntegral hab hb hβ]
    _ ≤ C * ε / β * |a| ^ β := by
      have hfac : 0 ≤ C * ε / β := by positivity
      calc
        _ = (C * ε / β) * (|a| ^ β - |b| ^ β) := by ring
        _ ≤ (C * ε / β) * |a| ^ β := by
          gcongr
          exact sub_le_self _ (Real.rpow_nonneg (abs_nonneg b) β)

end CriticalCollapse.O2Chain
