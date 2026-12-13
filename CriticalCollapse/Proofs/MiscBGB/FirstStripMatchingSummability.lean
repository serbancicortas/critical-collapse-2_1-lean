module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarVertical

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory intervalIntegral

/-- Graph node O2-J2 (RR-O2 §3.4, O2-L2). Integrate a summable
matching-curve estimate on a negative incoming segment. -/
theorem firstStrip_integral_abs_incoming_power {a b d M : ℝ}
    (hab : a ≤ b) (hb : b < 0) (hd : 0 < d) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume a b)
    (hpoint : ∀ t ∈ Icc a b, |F t| ≤ M * |t| ^ (d - 1)) :
    (∫ t in a..b, |F t|) ≤ M * (d⁻¹ * |a| ^ d) := by
  have ha : a < 0 := hab.trans_lt hb
  have hM : 0 ≤ M := by
    have h := (abs_nonneg (F a)).trans (hpoint a ⟨le_rfl, hab⟩)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (abs_pos.mpr ha.ne) _)
  have hcont : ContinuousOn (fun t : ℝ => |t| ^ (d - 1)) (Icc a b) := by
    intro t ht
    exact ContinuousAt.continuousWithinAt
      ((Real.continuousAt_rpow_const |t| (d - 1)
        (.inl (abs_ne_zero.mpr (ht.2.trans_lt hb).ne))).comp continuous_abs.continuousAt)
  have hneg : (∫ t in a..b, |t| ^ (d - 1)) = ∫ t in -b..-a, t ^ (d - 1) := by
    calc
      (∫ t in a..b, |t| ^ (d - 1)) = ∫ t in a..b, (-t) ^ (d - 1) := by
        apply integral_congr
        rw [uIcc_of_le hab]
        intro t ht
        simp only [abs_of_neg (ht.2.trans_lt hb)]
      _ = _ := integral_comp_neg (fun t : ℝ => t ^ (d - 1))
  calc
    _ ≤ ∫ t in a..b, M * |t| ^ (d - 1) :=
      integral_mono_on hab hF.abs ((hcont.const_mul M).intervalIntegrable_of_Icc hab) hpoint
    _ = M * (∫ t in -b..-a, t ^ (d - 1)) := by rw [intervalIntegral.integral_const_mul, hneg]
    _ ≤ M * (d⁻¹ * |a| ^ d) := by
      rw [abs_of_neg ha]
      exact mul_le_mul_of_nonneg_left
        (firstStrip_integral_power_upper (neg_pos.mpr hb) (neg_le_neg hab) hd) hM

/-- Graph node O2-J2 (RR-O2 §3.2–3.4). The factor |v_C| cancels
the trace denominator in both terms of (O2-4). -/
theorem firstStrip_matching_J2_bound {m v t eps d dBG Cℓ Cbg : ℝ}
    (hm : 0 ≤ m) (hv : v ≠ 0) (ht : t ≠ 0) (ht1 : |t| ≤ 1)
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (hd : d ≤ dBG)
    (hCbg : 0 ≤ Cbg) {dℓ bg : ℝ}
    (hℓ : |dℓ| ≤ Cℓ * eps * |t| ^ d / |v|)
    (hbg : |bg| ≤ Cbg * |t| ^ dBG / |v|) :
    |-(m * |v| / |t|) * (dℓ - eps * (2 - eps) * bg)| ≤
      (m * (Cℓ + 2 * Cbg)) * eps * |t| ^ (d - 1) := by
  have ht0 := abs_pos.mpr ht
  have hv0 := abs_pos.mpr hv
  have he2 : 0 ≤ eps * (2 - eps) := mul_nonneg he (by linarith)
  have he2' : eps * (2 - eps) ≤ 2 * eps := by nlinarith [sq_nonneg eps]
  have hbg' : |bg| ≤ Cbg * |t| ^ d / |v| :=
    hbg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hd) hCbg) hv0.le)
  have hdiff : |dℓ - eps * (2 - eps) * bg| ≤ (Cℓ + 2 * Cbg) * eps * |t| ^ d / |v| := by
    calc
      _ ≤ |dℓ| + eps * (2 - eps) * |bg| := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg he2] using abs_sub_le dℓ 0 (eps * (2 - eps) * bg)
      _ ≤ (Cℓ * eps * |t| ^ d / |v|) + (2 * eps) * (Cbg * |t| ^ d / |v|) :=
        add_le_add hℓ ((mul_le_mul_of_nonneg_right he2' (abs_nonneg bg)).trans
          (mul_le_mul_of_nonneg_left hbg' (by positivity)))
      _ = _ := by ring
  rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ m * |v| / |t| by positivity)]
  calc
    _ ≤ (m * |v| / |t|) * ((Cℓ + 2 * Cbg) * eps * |t| ^ d / |v|) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ = _ := by
      rw [Real.rpow_sub ht0, Real.rpow_one]
      field_simp [ht0.ne', hv0.ne']

/-- Graph node O2-MJ (RR-O2 §4.4). A positive exponent margin
absorbs the coefficient depending on the bootstrap constants into the
incoming cutoff. The resulting coefficient is independent of those
constants. -/
theorem firstStrip_J_difference_absorb {C B k gap : ℝ} (hB : 0 ≤ B)
    (hgap : 0 < gap) :
    ∃ uMax : ℝ, 0 < uMax ∧ uMax ≤ 1 ∧
      ∀ t eps diff : ℝ, 0 < t → t ≤ uMax → 0 ≤ eps →
        |diff| ≤ C * eps * t ^ k + B * eps * t ^ (k + gap) →
        |diff| ≤ (C + 1) * eps * t ^ k := by
  let uMax := (1 + B) ^ (-gap⁻¹)
  have hbase : 0 < 1 + B := by linarith
  have hU : 0 < uMax := Real.rpow_pos_of_pos hbase _
  have hU1 : uMax ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (inv_nonneg.mpr hgap.le))
  refine ⟨uMax, hU, hU1, ?_⟩
  intro t eps diff ht htU he hdiff
  have hUgap : uMax ^ gap = (1 + B)⁻¹ := by
    dsimp only [uMax]
    rw [← Real.rpow_mul hbase.le, neg_mul, inv_mul_cancel₀ hgap.ne',
      Real.rpow_neg_one]
  have hBpow : B * t ^ gap ≤ 1 := by
    calc
      _ ≤ B * uMax ^ gap :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htU hgap.le) hB
      _ = B / (1 + B) := by rw [hUgap, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hbase).2 (by linarith)
  calc
    |diff| ≤ C * eps * t ^ k + B * eps * t ^ (k + gap) := hdiff
    _ = C * eps * t ^ k + (B * t ^ gap) * (eps * t ^ k) := by
      rw [Real.rpow_add ht]
      ring
    _ ≤ C * eps * t ^ k + 1 * (eps * t ^ k) := by
      have hscale : 0 ≤ eps * t ^ k := by positivity
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hBpow hscale)
    _ = (C + 1) * eps * t ^ k := by ring

/-- Graph node O2-MJ (RR-O2 §4.4, O2-5). For the source weights
E = exp(J - Q), combine the J and Q bounds and absorb the coefficient
with the extra power of |u| into a single incoming cutoff. -/
theorem firstStrip_matching_weight_log_ratio {CJ CQ B k gap : ℝ}
    (hB : 0 ≤ B) (hgap : 0 < gap) :
    ∃ uMax : ℝ, 0 < uMax ∧ uMax ≤ 1 ∧
      ∀ t eps J Je Q Qe : ℝ, 0 < t → t ≤ uMax → 0 ≤ eps →
        |Je - J| ≤ CJ * eps * t ^ k + B * eps * t ^ (k + gap) →
        |Qe - Q| ≤ CQ * eps * t ^ k →
        |Real.log (Real.exp (Je - Qe) / Real.exp (J - Q))| ≤
          (CJ + CQ + 1) * eps * t ^ k := by
  obtain ⟨uMax, hU, hU1, hcut⟩ :=
    firstStrip_J_difference_absorb (C := CJ + CQ) (k := k) hB hgap
  refine ⟨uMax, hU, hU1, ?_⟩
  intro t eps J Je Q Qe ht htU he hJ hQ
  rw [Real.log_div (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp,
    show Je - Qe - (J - Q) = (Je - J) - (Qe - Q) by ring]
  apply hcut t eps _ ht htU he
  calc
    _ ≤ |Je - J| + |Qe - Q| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (Je - J) 0 (Qe - Q)
    _ ≤ (CJ * eps * t ^ k + B * eps * t ^ (k + gap)) + CQ * eps * t ^ k := add_le_add hJ hQ
    _ = _ := by ring

end CriticalCollapse.MiscBGB
