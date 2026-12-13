module

public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals
public import CriticalCollapse.Proofs.RiiEps.RetainedWidthLoss

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

/-- Graph node RIIE1-D2SHARP (D64 §3.6):
a mixed propagator moment with an integrable incoming monomial and
a second monomial controlled by the matching endpoint. -/
theorem retained_mixed_power_moment {u b h Y q : ℝ}
    (hub : u ≤ b) (hb : b < 0) (hY : 0 ≤ Y)
    (hp : 0 ≤ 2*h+1/2+q) (hq : q+1/2 ≤ -2) :
    let U := -u
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    (∫ t in u..b, K t*(-t)^q) ≤
      2*U^(q+1) + 2*U^(-(1/2 : ℝ))*(Y/(U^h+Y))^2*(-b)^(q+3/2) := by
  intro U K
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU h
  have hd : 0 < U^h+Y := add_pos_of_pos_of_nonneg hX hY
  have hs (t : ℝ) (ht : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  have cPow (p : ℝ) : ContinuousOn (fun t : ℝ => (-t)^p) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t ht => Or.inl (hs t ht).ne')
  have cK : ContinuousOn K (Icc u b) :=
    (ContinuousOn.sqrt (continuousOn_id.neg.div_const U)).mul
      ((((cPow h).add continuousOn_const).div_const _).pow 2)
  let p := 2*h+1/2+q
  let k := q+(1/2 : ℝ)
  let A := 2*U^(-2*h-1/2)
  let B := 2*U^(-(1/2 : ℝ))*(Y/(U^h+Y))^2
  have cA : ContinuousOn (fun t : ℝ => A*(-t)^p) (Icc u b) :=
    continuousOn_const.mul (cPow p)
  have cB : ContinuousOn (fun t : ℝ => B*(-t)^k) (Icc u b) :=
    continuousOn_const.mul (cPow k)
  have hpoint (t : ℝ) (ht : t ∈ Icc u b) : K t*(-t)^q ≤
      A*(-t)^p+B*(-t)^k := by
    have hs0 := hs t ht
    have hr : 0 ≤ (-t)^h/(U^h+Y) := div_nonneg (by positivity) hd.le
    have hr' : (-t)^h/(U^h+Y) ≤ (-t)^h/U^h :=
      div_le_div_of_nonneg_left (by positivity) hX (le_add_of_nonneg_right hY)
    have hsq : (((-t)^h+Y)/(U^h+Y))^2 ≤
        2*(((-t)^h/U^h)^2+(Y/(U^h+Y))^2) := by
      rw [add_div]
      have hh := pow_le_pow_left₀ hr hr' 2
      nlinarith only [hh, sq_nonneg ((-t)^h/(U^h+Y)-Y/(U^h+Y))]
    calc
      _ ≤ (Real.sqrt ((-t)/U) *
          (2*(((-t)^h/U^h)^2+(Y/(U^h+Y))^2)))*(-t)^q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
          (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, Real.div_rpow hs0.le hU.le, div_pow,
          ← Real.rpow_mul_natCast hs0.le, ← Real.rpow_mul_natCast hU.le]
        simp only [Nat.cast_ofNat]
        have hp' : (-t)^p = (-t)^(1/2 : ℝ)*(-t)^(h*2)*(-t)^q := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
          congr 1
          dsimp [p]
          ring
        have hq' : (-t)^k = (-t)^(1/2 : ℝ)*(-t)^q := by
          rw [← Real.rpow_add hs0]
          congr 1
          dsimp [k]
          ring
        have hA : U^(-2*h-1/2) = (U^(1/2 : ℝ))⁻¹*(U^(h*2))⁻¹ := by
          rw [← Real.rpow_neg hU.le, ← Real.rpow_neg hU.le, ← Real.rpow_add hU]
          congr 1
          ring
        dsimp only [A,B]
        rw [hp',hq',hA,Real.rpow_neg hU.le]
        ring
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hu : (∫ t in u..b, (-t)^p) ≤ U^(p+1) :=
    (negative_power_integral_upper (a := u) (p := p) (by change -1 < 2*h+1/2+q; linarith) hb.le).trans
      (div_le_self (by positivity) (by change 1 ≤ 2*h+1/2+q+1; linarith))
  have hl : (∫ t in u..b, (-t)^k) ≤ (-b)^(k+1) :=
    (negative_power_integral_lower_endpoint hub hb (p := k) (by dsimp [k]; linarith)).trans
      (div_le_self (Real.rpow_nonneg (neg_pos.mpr hb).le _) (by dsimp [k]; linarith))
  calc
    _ ≤ ∫ t in u..b, A*(-t)^p+B*(-t)^k :=
      intervalIntegral.integral_mono_on hub
        ((cK.mul (cPow _)).intervalIntegrable_of_Icc hub)
        ((cA.add cB).intervalIntegrable_of_Icc hub) hpoint
    _ = A*(∫ t in u..b, (-t)^p)+B*(∫ t in u..b, (-t)^k) := by
      rw [intervalIntegral.integral_add (cA.intervalIntegrable_of_Icc hub)
        (cB.intervalIntegrable_of_Icc hub), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    _ ≤ A*U^(p+1)+B*(-b)^(k+1) :=
      add_le_add (mul_le_mul_of_nonneg_left hu hA) (mul_le_mul_of_nonneg_left hl hB)
    _ = _ := by
      dsimp only [A,B]
      rw [mul_assoc (2 : ℝ), ← Real.rpow_add hU,
        show -2*h-1/2+(p+1) = q+1 by dsimp [p]; ring,
        show k+1 = q+3/2 by dsimp [k]; ring]

/-- Graph node RIIE1-D2SHARP (D64 §3.6, J₁ and the pure incoming part of J₃):
the whole characteristic moment keeps a pure incoming term and a term
with the squared outgoing denominator ratio. -/
theorem retained_whole_j1 {u b h Y loss : ℝ}
    (hub : u ≤ b) (hb : b < 0) (hY : 0 ≤ Y)
    (hp : 0 ≤ 2*h-5/2-loss) (hloss : 0 ≤ loss) :
    let U := -u
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    (∫ t in u..b, K t*(-t)^(-3-loss)) ≤
      2*U^(-2-loss) + 2*U^(-(1/2 : ℝ))*(Y/(U^h+Y))^2*(-b)^(-3/2-loss) := by
  intro U K
  simpa only [show -3-loss+(1 : ℝ) = -2-loss by ring,
    show -3-loss+(3/2 : ℝ) = -3/2-loss by ring] using
    retained_mixed_power_moment (q := -3-loss) hub hb hY (by linarith) (by linarith)

/-- Graph node RIIE1-D2SHARP (review C-AQ, J₁):
the matching-curve estimate converts the endpoint remainder into one
outgoing power while the pure incoming term keeps its own loss. -/
theorem retained_whole_j1_sharp {n u b W C loss : ℝ}
    (hn : 4 ≤ n) (hub : u ≤ b) (hb : b < 0) (hU1 : -u ≤ 1)
    (hW : 0 < W) (hW1 : W ≤ 1) (hC : 0 < C)
    (hloss : 0 ≤ loss) (hloss1 : loss ≤ 1/8) :
    let U := -u
    let h := 3-1/(2*n)
    let beta := h/(2*n)
    let Y := W^(2*n-1)
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    W ≤ C*(-b)^beta →
    (∫ t in u..b, K t*(-t)^(-3-loss)) ≤
      2*U^(-2-loss)+2*C^((3/2+loss)/beta)*W*U^(-(25/4 : ℝ)) := by
  intro U h beta Y K hcurve
  have hn0 : 0 < n := by linarith
  have hhLower : 23/8 ≤ h := by
    have hi : 1/(2*n) ≤ (1/8 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [h]
    linarith
  have hhUpper : h ≤ 3 := by
    dsimp [h]
    exact sub_le_self _ (by positivity)
  have hbeta : 0 < beta := div_pos (by linarith) (by positivity)
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU h
  have hY : 0 < Y := Real.rpow_pos_of_pos hW _
  have hd : 0 < U^h+Y := add_pos hX hY
  let e := (3/2+loss)/beta
  have heUpper : e ≤ 2*n-2 := by
    have hh' : 0 < h := by linarith
    have hbound : (13/4 : ℝ)*n ≤ (2*n-2)*h := by
      have hhN := mul_le_mul_of_nonneg_left hhLower (show 0 ≤ 2*n-2 by linarith)
      linarith
    have hnum : (3/2+loss)*(2*n) ≤ (13/4 : ℝ)*n := by
      have hmul := mul_le_mul_of_nonneg_right hloss1 (show 0 ≤ 2*n by positivity)
      linarith
    dsimp only [e,beta]
    rw [div_div_eq_mul_div]
    exact (div_le_iff₀ hh').mpr (hnum.trans hbound)
  have hEndpoint := retained_curve_endpoint_loss (neg_pos.mpr hb) hW hbeta hC
    (show 0 ≤ 3/2+loss by linarith) hcurve
  have he : (-b)^(-3/2-loss) ≤ C^e*W^(-e) := by
    have heq : (-3/2-loss : ℝ) = -(3/2+loss) := by ring
    calc
      _ = (-b)^(-(3/2+loss)) := congrArg (fun z : ℝ => (-b)^z) heq
      _ ≤ _ := by simpa only [e, neg_div] using hEndpoint
  have hratio0 : 0 ≤ Y/(U^h+Y) := by positivity
  have hratio1 : Y/(U^h+Y) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hratio : (Y/(U^h+Y))^2 ≤ Y/U^h := by
    rw [pow_two]
    exact ((mul_le_mul_of_nonneg_left hratio1 hratio0).trans_eq (mul_one _)).trans
      (div_le_div_of_nonneg_left hY.le hX (by linarith))
  have hm := retained_whole_j1 (h := h) hub hb hY.le (by linarith) hloss
  change (∫ t in u..b, K t*(-t)^(-3-loss)) ≤ _ at hm
  refine hm.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ 2*U^(-(1/2 : ℝ))*(Y/U^h)*(C^e*W^(-e)) := by
      have hb0 : 0 < -b := neg_pos.mpr hb
      gcongr
    _ = 2*C^e*W^(2*n-1-e)*U^(-h-1/2) := by
      dsimp only [Y]
      rw [div_eq_mul_inv (W^(2*n-1)), ← Real.rpow_neg hU.le,
        sub_eq_add_neg (2*n-1) e, sub_eq_add_neg (-h) (1/2),
        Real.rpow_add hW (2*n-1) (-e), Real.rpow_add hU (-h) (-(1/2 : ℝ))]
      ring
    _ ≤ 2*C^e*W*U^(-(25/4 : ℝ)) := by
      have hw : W^(2*n-1-e) ≤ W := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hW hW1 (show 1 ≤ 2*n-1-e by linarith)
      have hu := Real.rpow_le_rpow_of_exponent_ge hU hU1
        (show -(25/4 : ℝ) ≤ -h-1/2 by linarith)
      gcongr

/-- Graph node RIIE1-D2SHARP (D64 §3.6, incoming-radius part of J₄):
the coarser background angular estimate with cost 13/2 suffices for this
coefficient. A fractional power of the mixed denominator pays for the
matching-endpoint loss and preserves the outgoing factor. -/
theorem retained_j4_radius_coarse_angular {n u b W C loss : ℝ}
    (hn : 4 ≤ n) (hub : u ≤ b) (hb : b < 0) (hU1 : -u ≤ 1)
    (hW : 0 < W) (hW1 : W ≤ 1) (hC : 0 < C)
    (hloss : 0 ≤ loss) (hloss1 : loss ≤ 1/8) :
    let U := -u
    let a := 1-1/(2*n)
    let h := a+2
    let beta := h/(2*n)
    let Y := W^(2*n-1)
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    W ≤ C*(-b)^beta →
    W*(∫ t in u..b, K t*(-t)^(a-13/2-loss)) ≤
      (2+2*C^((5-a+loss)/beta))*W*U^(-(25/4 : ℝ)) := by
  intro U a h beta Y K hcurve
  have hn0 : 0 < n := by linarith
  have ha : 7/8 ≤ a := by
    have hi : 1/(2*n) ≤ (1/8 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [a]
    linarith
  have ha1 : a ≤ 1 := by dsimp [a]; exact sub_le_self _ (by positivity)
  have hh : 0 < h := by dsimp [h]; linarith
  have hbeta : 0 < beta := div_pos hh (by positivity)
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU h
  have hY : 0 < Y := Real.rpow_pos_of_pos hW _
  have hD : 0 < U^h+Y := add_pos hX hY
  let e := (5-a+loss)/beta
  have hE : e ≤ (2*n-1)*(7/4) := by
    apply (div_le_iff₀ hbeta).mpr
    have hIdentity : (2*n-1)*(7/4)*beta = (7/4)*a*h := by
      dsimp only [beta,a]
      field_simp
    rw [hIdentity]
    have hh0 : 23/8 ≤ h := by dsimp [h]; linarith
    have hh1 := mul_le_mul ha hh0 (by norm_num : (0 : ℝ) ≤ 23/8) (by linarith : 0 ≤ a)
    linarith
  have hEndpoint := retained_curve_endpoint_loss (neg_pos.mpr hb) hW hbeta hC
    (show 0 ≤ 5-a+loss by linarith) hcurve
  have he : (-b)^(a-5-loss) ≤ C^e*W^(-e) := by
    have eq : a-5-loss = -(5-a+loss) := by ring
    rw [eq]
    simpa only [e,neg_div] using hEndpoint
  let z := Y/(U^h+Y)
  let t := Y/U^h
  have ht : 0 < t := div_pos hY hX
  have hz : 0 ≤ z := div_nonneg hY.le hD.le
  have hz1 : z ≤ 1 := (div_le_one hD).mpr (by linarith)
  have hzt : z ≤ t := div_le_div_of_nonneg_left hY.le hX (by linarith)
  have hInterpolate : z^2 ≤ t^(7/4 : ℝ) := by
    rcases le_total t 1 with hs | hs
    · have hzsq := pow_le_pow_left₀ hz hzt 2
      exact hzsq.trans (by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge ht hs (by norm_num))
    · have h1 := pow_le_pow_left₀ hz hz1 2
      exact (h1.trans_eq (by norm_num)).trans (Real.one_le_rpow hs (by norm_num))
  have hR : 0 ≤ (2*n-1)*(7/4)-e := by linarith
  have hWpow : W^((2*n-1)*(7/4)-e) ≤ 1 := Real.rpow_le_one hW.le hW1 hR
  have hUpow : U^(-(1/2 : ℝ)-h*(7/4)) ≤ U^(-(25/4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by dsimp [h]; linarith)
  have hr : 2*U^(-(1/2 : ℝ))*z^2*(-b)^(a-5-loss) ≤
      2*C^e*U^(-(25/4 : ℝ)) := by
    have hb0 : 0 < -b := neg_pos.mpr hb
    calc
      _ ≤ 2*U^(-(1/2 : ℝ))*t^(7/4 : ℝ)*(C^e*W^(-e)) := by gcongr
      _ = 2*C^e * (W^((2*n-1)*(7/4)-e)*U^(-(1/2 : ℝ)-h*(7/4))) := by
        dsimp only [t,Y]
        rw [Real.div_rpow (Real.rpow_nonneg hW.le _) hX.le, ← Real.rpow_mul hW.le,
          ← Real.rpow_mul hU.le]
        simp only [div_eq_mul_inv]
        rw [← Real.rpow_neg hU.le]
        simp only [sub_eq_add_neg, Real.rpow_add hW, Real.rpow_add hU]
        ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_left
          (mul_le_mul hWpow hUpow (by positivity) (by norm_num)) (show 0 ≤ 2*C^e by positivity)
  have hm := retained_mixed_power_moment (h := h) (q := a-13/2-loss) hub hb hY.le
    (by dsimp [h]; linarith) (by linarith)
  change (∫ t in u..b, K t*(-t)^(a-13/2-loss)) ≤ _ at hm
  rw [show a-13/2-loss+(1 : ℝ) = a-11/2-loss by ring,
    show a-13/2-loss+(3/2 : ℝ) = a-5-loss by ring] at hm
  have hIn : U^(a-11/2-loss) ≤ U^(-(25/4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hAll := hm.trans (add_le_add (mul_le_mul_of_nonneg_left hIn (by norm_num)) hr)
  exact (mul_le_mul_of_nonneg_left hAll hW.le).trans_eq (by ring)

end CriticalCollapse.RiiEps
