module

public import CriticalCollapse.Proofs.O2Chain.Concentration
public import CriticalCollapse.Proofs.O2Chain.RadiusIntegration
public import CriticalCollapse.Proofs.O2Chain.WeakBounds

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory DoubleNull

/-- Graph node O2-MJ (RR-O2 §4.0, K3): the logarithmic moment on a
negative null segment, with the exact positive power and endpoint-uniform
coefficient. This includes arbitrarily short terminal segments. -/
theorem o2Mj_negativeLogMoment {a b β : ℝ}
    (hab : a ≤ b) (hb : b < 0) (ha1 : |a| ≤ 1) (hβ : 0 < β) :
    (∫ t in a..b, |t| ^ (β - 1) * (1 + Real.log (1 / |t|))) ≤
      |a| ^ β / β * (1 + Real.log (1 / |a|) + 1 / β) := by
  have ha := hab.trans_lt hb
  have hx : 0 < -b := neg_pos.mpr hb
  have hxy : -b ≤ -a := neg_le_neg hab
  have hy : 0 < -a := neg_pos.mpr ha
  have hy1 : -a ≤ 1 := by simpa only [abs_of_neg ha] using ha1
  have hp : ContinuousOn (fun s : ℝ => s ^ (β - 1)) (Icc (-b) (-a)) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (hx.trans_le hs.1).ne')
  have hl : ContinuousOn (fun s : ℝ => Real.log (-a) - Real.log s) (Icc (-b) (-a)) :=
    continuousOn_const.sub (continuousOn_id.log (fun s hs => (hx.trans_le hs.1).ne'))
  have hiP := hp.intervalIntegrable_of_Icc (μ := volume) hxy
  have hiM : IntervalIntegrable (fun s : ℝ => s ^ (β - 1) * (Real.log (-a) - Real.log s))
      volume (-b) (-a) := (hp.mul hl).intervalIntegrable_of_Icc hxy
  let P := ∫ s in (-b)..(-a), s ^ (β - 1)
  have hM := o2M2_powerLogMoment_le (p := β - 1) hx hxy (by linarith)
  simp only [sub_add_cancel] at hM
  have hP : P ≤ (-a) ^ β / β := by
    dsimp [P]
    rw [integral_rpow (Or.inl (by linarith : -1 < β - 1)), sub_add_cancel]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hx.le _)) hβ.le
  have hell : 0 ≤ 1 + Real.log (1 / (-a)) := by
    have hh := Real.log_nonneg ((le_div_iff₀ hy).mpr (by simpa using hy1))
    linarith
  have hsplit : (∫ s in (-b)..(-a), s ^ (β - 1) * (1 + Real.log (1 / s))) =
      (1 + Real.log (1 / (-a))) * P +
        ∫ s in (-b)..(-a), s ^ (β - 1) * (Real.log (-a) - Real.log s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hiP.const_mul _) hiM]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    simp only [one_div, Real.log_inv]
    ring
  calc
    _ = ∫ t in a..b, (-t) ^ (β - 1) * (1 + Real.log (1 / (-t))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      dsimp only
      rw [abs_of_neg (ht.2.trans_lt hb)]
    _ = ∫ s in (-b)..(-a), s ^ (β - 1) * (1 + Real.log (1 / s)) :=
      intervalIntegral.integral_comp_neg (fun s : ℝ => s ^ (β - 1) * (1 + Real.log (1 / s)))
    _ = _ := hsplit
    _ ≤ (1 + Real.log (1 / (-a))) * P + P / β := add_le_add le_rfl hM
    _ = (1 + Real.log (1 / (-a)) + 1 / β) * P := by ring
    _ ≤ (1 + Real.log (1 / (-a)) + 1 / β) * ((-a) ^ β / β) := by
      exact mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := by rw [abs_of_neg ha]; ring

/-- Graph node O2-MJ (RR-O2 §4.0, K3): the integrable logarithmic
kernel has uniformly bounded mass for every fixed 0 < beta <= 1. -/
theorem o2Mj_negativeLogUniform {a b β : ℝ}
    (hab : a ≤ b) (hb : b < 0) (ha1 : |a| ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    (∫ t in a..b, |t| ^ (β - 1) * (1 + Real.log (1 / |t|))) ≤ 2 / β ^ 2 := by
  have ha0 : 0 < |a| := abs_pos.mpr (hab.trans_lt hb).ne
  have hlog := o2C2w_logLoss |a| β ha0 hβ hβ1
  have hpower : |a| ^ β * (1 + Real.log (1 / |a|)) ≤ β⁻¹ := by
    have hh := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (abs_nonneg a) β)
    have heq : |a| ^ β * |a| ^ (-β) = 1 := by
      rw [← Real.rpow_add ha0, add_neg_cancel, Real.rpow_zero]
    calc
      _ ≤ |a| ^ β * (β⁻¹ * |a| ^ (-β)) := hh
      _ = _ := by rw [← mul_assoc, mul_right_comm, heq]; ring
  have hp : |a| ^ β ≤ 1 := Real.rpow_le_one (abs_nonneg a) ha1 hβ.le
  have hh := o2Mj_negativeLogMoment hab hb ha1 hβ
  have hnum : |a| ^ β * (1 + Real.log (1 / |a|)) + |a| ^ β / β ≤ 2 / β := by
    have hdiv := div_le_div_of_nonneg_right hp hβ.le
    calc
      _ ≤ β⁻¹ + 1 / β := add_le_add hpower hdiv
      _ = _ := by ring
  have hbnd := div_le_div_of_nonneg_right hnum hβ.le
  calc
    _ ≤ _ := hh
    _ = (|a| ^ β * (1 + Real.log (1 / |a|)) + |a| ^ β / β) / β := by ring
    _ ≤ (2 / β) / β := hbnd
    _ = _ := by ring

/-- Graph node O2-MJ (RR-O2 §4.0, K4): integrate the genuine C0
outgoing-radius profile from the matching boundary. The estimate retains
the boundary error and derives the full segment contribution. -/
theorem o2Mj_radiusProfile_integral
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {u b v q B X : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (hbv : b ≤ v) (hv : v < 0) (hq : q < 1) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hseg : ∀ t ∈ Icc b v, (u, t) ∈ D)
    (hprofile : ∀ t ∈ Icc b v, |partialV D r (u, t)| ≤ B * (1 + X * |t| ^ (-q))) :
    |r (u, v) - |u| / 2| ≤ |r (u, b) - |u| / 2| +
      B * (|b| + X * |b| ^ (1 - q) / (1 - q)) := by
  have hβ : 0 < 1 - q := by linarith
  have hcont : ContinuousOn (fun t => partialV D r (u, t)) (Icc b v) :=
    (contDiffOn_partialV (n := 1) hr hD).continuousOn.comp (by fun_prop) hseg
  have hpow : ContinuousOn (fun t : ℝ => |t| ^ (-q)) (Icc b v) :=
    continuousOn_id.abs.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hv).ne))
  have hi := hcont.intervalIntegrable_of_Icc (μ := volume) hbv
  have hip : ContinuousOn (fun t : ℝ => B * (1 + X * |t| ^ (-q))) (Icc b v) :=
    (continuousOn_const.add (hpow.const_mul X)).const_mul B
  have hFTC := Energy2.integral_partialV_segment hD (hr.of_le (by norm_num))
    (a := b) (b := v) (u := u) (by simpa only [uIcc_of_le hbv] using hseg)
  have hInt : (∫ t in b..v, |partialV D r (u, t)|) ≤
      B * (|b| + X * |b| ^ (1 - q) / (1 - q)) := by
    calc
      _ ≤ ∫ t in b..v, B * (1 + X * |t| ^ (-q)) :=
        intervalIntegral.integral_mono_on hbv hi.abs (hip.intervalIntegrable_of_Icc hbv) hprofile
      _ = B * ((v - b) + X * ((|b| ^ (1 - q) - |v| ^ (1 - q)) / (1 - q))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          intervalIntegrable_const ((hpow.intervalIntegrable_of_Icc hbv).const_mul X),
          intervalIntegral.integral_const, smul_eq_mul, mul_one,
          intervalIntegral.integral_const_mul]
        have heq := o2J2_powerIntegral hbv hv hβ
        simp only [show (1 - q) - 1 = -q by ring] at heq
        rw [heq]
      _ ≤ _ := by
        have hlen : v - b ≤ |b| := by rw [abs_of_neg (hbv.trans_lt hv)]; linarith
        have hp := Real.rpow_nonneg (abs_nonneg v) (1 - q)
        have hterm := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sub_le_self (|b| ^ (1 - q)) hp) hβ.le) hX
        have hh := mul_le_mul_of_nonneg_left (add_le_add hlen hterm) hB
        convert hh using 1 <;> ring
  calc
    _ = |(r (u, b) - |u| / 2) + (r (u, v) - r (u, b))| := by congr 1; ring
    _ ≤ |r (u, b) - |u| / 2| + |r (u, v) - r (u, b)| := abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [← hFTC]
      exact (intervalIntegral.abs_integral_le_integral_abs hbv).trans hInt

end CriticalCollapse.O2Chain
