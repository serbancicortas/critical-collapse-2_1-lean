module

public import CriticalCollapse.Proofs.EpsChainB.RealResidualIntegral

@[expose] public section

namespace CriticalCollapse.Prio12
open Set EpsChainB RiiEps

/-- Supporting step for RR-64-B1 (RR64B-CLOSE §3.4, L.1629 and L.1662).
The two pointwise matching-curve bounds give the boundary energies with
the original real-index exponents. The explicit coefficient depends
only on the fixed index cap, curve coefficient cap, and datum bound. -/
theorem strip2B_realFirstStripBoundaryEnergy {N Kmax M : ℝ}
    (hKmax : 1 ≤ Kmax) (hM : 0 ≤ M) :
    ∀ {m K u V t : ℝ}, 2 ≤ m → m ≤ N → 0 < K → K ≤ Kmax →
      u ≤ t → t < 0 → V ≤ 0 →
      ∀ {F G : ℝ → ℝ},
      let a := 1-1/(2*m)
      let α := a*(a+1)
      let β := 2-α
      let e := m*(4*m-1)/(6*m-1)
      let L := -(K*(-u)^β)
      L ≤ V →
      (∀ z ∈ Icc L V, |F z| ≤ M*|z|^e) →
      (∀ s ∈ Icc u t, |G s| ≤ M*|s|^(1-α)) →
      (∫ z in L..V, F z^2) ≤ (M^2*Kmax^(2*N+1))*(-u)^(2+(4*m-1)/(4*m^2)) ∧
      (∫ s in u..t, |s|^a*G s^2) ≤ (M^2*N)*(-u)^((5*m-1)/(2*m^2)) := by
  intro m K u V t hm hmN hK hKK hut ht hV F G a α β e L hLV hF hG
  have hm0 : 0 < m := by linarith
  have hu0 : 0 < -u := neg_pos.mpr (hut.trans_lt ht)
  have he : 0 ≤ e := div_nonneg (mul_nonneg hm0.le (by linarith)) (by linarith)
  have heN : e ≤ N := by
    apply le_trans _ hmN
    exact (div_le_iff₀ (show 0 < 6*m-1 by linarith)).mpr (by nlinarith)
  have hOut : β*(2*e+1) = 2+(4*m-1)/(4*m^2) := by
    have hm6 : 6*m-1 ≠ 0 := by linarith
    have hβ : β = (6*m-1)/(4*m^2) := by
      dsimp [β,α,a]
      field_simp
      ring
    have hexp : 2*e+1 = (2*m*(4*m-1)+(6*m-1))/(6*m-1) := by
      dsimp only [e]
      apply (eq_div_iff hm6).mpr
      rw [add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hm6]
      ring
    rw [hβ,hexp]
    field_simp [hm6,hm0.ne']
    ring
  let p := a+2*(1-α)
  have hIn : p+1 = (5*m-1)/(2*m^2) := by
    dsimp [p,α,a]
    field_simp
    ring
  have hp1 : 0 < p+1 := by rw [hIn]; exact div_pos (by linarith) (by positivity)
  have hp : -1 < p := by linarith
  have hW (z : ℝ) (hz : z ∈ Icc L V) : |z| = -z :=
    abs_of_nonpos (hz.2.trans hV)
  have hPowOut (z : ℝ) (hz : z ∈ Icc L V) : F z^2 ≤ M^2*(-z)^(2*e) := by
    have hs := (sq_le_sq₀ (abs_nonneg (F z)) (mul_nonneg hM
      (Real.rpow_nonneg (abs_nonneg z) e))).mpr (hF z hz)
    rw [sq_abs,mul_pow,← Real.rpow_mul_natCast (abs_nonneg z),hW z hz] at hs
    simpa only [Nat.cast_ofNat,mul_comm e] using hs
  have hPowIn (s : ℝ) (hs : s ∈ Icc u t) : |s|^a*G s^2 ≤ M^2*(-s)^p := by
    have hs0 : 0 < -s := neg_pos.mpr (hs.2.trans_lt ht)
    have hq := (sq_le_sq₀ (abs_nonneg (G s)) (mul_nonneg hM
      (Real.rpow_nonneg (abs_nonneg s) (1-α)))).mpr (hG s hs)
    rw [sq_abs,mul_pow,← Real.rpow_mul_natCast (abs_nonneg s),abs_of_neg (hs.2.trans_lt ht)] at hq
    rw [abs_of_neg (hs.2.trans_lt ht)]
    calc
      _ ≤ (-s)^a*(M^2*(-s)^((1-α)*2)) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = M^2*((-s)^a*(-s)^(2*(1-α))) := by
        rw [show (1-α)*2 = 2*(1-α) by ring]
        ring
      _ = _ := by rw [← Real.rpow_add hs0]
  have hC : K^(2*e+1) ≤ Kmax^(2*N+1) :=
    (Real.rpow_le_rpow hK.le hKK (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hKmax (by linarith))
  have hInv : (p+1)⁻¹ ≤ N := by
    have H : 1/m ≤ p+1 := by
      rw [hIn]
      apply (le_div_iff₀ (by positivity : 0 < 2*m^2)).mpr
      have hpw : 1/m*(2*m^2) = 2*m := by field_simp
      rw [hpw]
      linarith
    have H' := inv_anti₀ (one_div_pos.mpr hm0) H
    rw [one_div, inv_inv] at H'
    exact H'.trans hmN
  constructor
  · have hInt := nonnegative_intervalIntegral_le hLV (f := fun z => F z^2)
      (g := fun z => M^2*(-z)^(2*e)) (fun _ _ => sq_nonneg _)
      ((continuous_const.mul (continuous_id.neg.rpow_const
        (fun _ => Or.inr (by positivity : 0 ≤ 2*e)))).continuousOn) hPowOut
    apply hInt.trans
    rw [intervalIntegral.integral_const_mul]
    have hP := negative_power_integral_upper (a := L) (b := V) (p := 2*e) (by linarith) hV
    apply (mul_le_mul_of_nonneg_left hP (sq_nonneg M)).trans
    have hbase : (-L)^(2*e+1) = K^(2*e+1)*(-u)^(2+(4*m-1)/(4*m^2)) := by
      change (-(-(K*(-u)^β)))^(2*e+1) = _
      rw [neg_neg,Real.mul_rpow hK.le (Real.rpow_nonneg hu0.le _),
        ← Real.rpow_mul hu0.le,hOut]
    rw [hbase]
    have hden : 1 ≤ 2*e+1 := by linarith
    have hQ : 0 ≤ K^(2*e+1)*(-u)^(2+(4*m-1)/(4*m^2)) := by positivity
    calc
      _ ≤ M^2*(K^(2*e+1)*(-u)^(2+(4*m-1)/(4*m^2))) :=
        mul_le_mul_of_nonneg_left (div_le_self hQ hden) (sq_nonneg M)
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
  · have hcont : ContinuousOn (fun s : ℝ => M^2*(-s)^p) (Icc u t) :=
      continuousOn_const.mul (continuousOn_id.neg.rpow_const
        (fun s hs => Or.inl (neg_pos.mpr (hs.2.trans_lt ht)).ne'))
    have hInt := nonnegative_intervalIntegral_le hut
      (fun s _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg s) a) (sq_nonneg (G s)))
      hcont hPowIn
    apply hInt.trans
    rw [intervalIntegral.integral_const_mul]
    have hP := negative_power_integral_upper (a := u) (b := t) hp ht.le
    apply (mul_le_mul_of_nonneg_left hP (sq_nonneg M)).trans
    calc
      _ = M^2*(p+1)⁻¹*(-u)^(p+1) := by ring
      _ ≤ _ := by rw [← hIn]; gcongr

end CriticalCollapse.Prio12
