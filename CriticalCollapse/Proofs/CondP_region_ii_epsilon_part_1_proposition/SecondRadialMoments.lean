module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SecondRadialCharacteristic
public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedWidthLoss. -/
namespace CriticalCollapse.RiiEps.FirstStripD2

/-- Graph node RIIE1-D2SHARP (review C-AQ, restoration of the losses):
the strip-width coefficient and both incoming and outgoing power losses
are kept in the small-outgoing retained envelope. -/
theorem retained_width_with_loss {n U W C inLoss outLoss : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hC : 0 < C) (hout : outLoss ≤ n-3) :
    let a := 1-1/(2*n)
    let beta := (a+2)/(2*n)
    W ≤ C*U^beta →
    inLoss+beta*outLoss ≤ 23/64 →
    W^(n-2-outLoss)*U^(-2*a-9/2-inLoss) ≤
      C^(n-3-outLoss)*W*U^(-(25/4 : ℝ)) := by
  intro a beta hwidth hloss
  have hn0 : 0 < n := by linarith
  let p := n-3-outLoss
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hidentity : beta*(n-3)-2*a-9/2 = -(5+15/(4*n)-3/(4*n^2)) := by
    dsimp [beta,a]
    field_simp
    ring
  have hpw : W^(n-2-outLoss) = W*W^p := by
    rw [show n-2-outLoss = 1+p by dsimp [p]; ring, Real.rpow_add hW, Real.rpow_one]
  have hWpow : W^p ≤ C^p*U^(beta*p) := by
    calc
      _ ≤ (C*U^beta)^p := Real.rpow_le_rpow hW.le hwidth hp
      _ = _ := by rw [Real.mul_rpow hC.le (Real.rpow_nonneg hU.le _), ← Real.rpow_mul hU.le]
  have hcost : -(25/4 : ℝ) ≤ beta*p+(-2*a-9/2-inLoss) := by
    dsimp only [p]
    rw [mul_sub]
    linarith only [hidentity, hloss, saturated_exponent hn]
  calc
    _ = W*W^p*U^(-2*a-9/2-inLoss) := by rw [hpw]
    _ ≤ W*(C^p*U^(beta*p))*U^(-2*a-9/2-inLoss) := by gcongr
    _ = C^p*W*U^(beta*p+(-2*a-9/2-inLoss)) := by
      rw [Real.rpow_add hU]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hcost) (by positivity)

/-- Graph node RIIE1-D2SHARP (review C-AQ, curve-endpoint loss):
the matching-curve comparison converts a power of the lower incoming
endpoint to the corresponding outgoing power with its coefficient. -/
theorem retained_curve_endpoint_loss {s W beta C loss : ℝ}
    (hs : 0 < s) (hW : 0 < W) (hbeta : 0 < beta) (hC : 0 < C)
    (hloss : 0 ≤ loss) (hcurve : W ≤ C*s^beta) :
    s^(-loss) ≤ C^(loss/beta)*W^(-loss/beta) := by
  have hw : W/C ≤ s^beta := (div_le_iff₀ hC).mpr (by simpa [mul_comm] using hcurve)
  have hp : -loss/beta ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hloss) hbeta.le
  have hh := Real.rpow_le_rpow_of_nonpos (div_pos hW hC) hw hp
  rw [← Real.rpow_mul hs.le, show beta*(-loss/beta) = -loss by field_simp,
    Real.div_rpow hW.le hC.le, div_eq_mul_inv, ← Real.rpow_neg hC.le,
    show -(-loss/beta) = loss/beta by ring, mul_comm (W^(-loss/beta))] at hh
  exact hh

/-- Graph node RIIE1-D2SHARP (review C-AQ, nonsaturated middle rows):
the observation loss fits inside the 23/56 margin above the retained
large-outgoing exponent. -/
theorem retained_nonsaturated_with_loss {n U W loss : ℝ}
    (hn : 4 ≤ n) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hwidth : U^((3-1/(2*n))/(2*n-1)) ≤ W)
    (hloss : loss ≤ 23/56) :
    U^(1-1/(2*n)+3/2-loss)*W^(-5*n+1) ≤ W*U^(-(25/4 : ℝ)) := by
  have h := retained_nonsaturated_bound hn hU hU1 hW hwidth
  calc
    _ = (U^(1-1/(2*n)+3/2)*W^(-5*n+1))*U^(-loss) := by
      rw [sub_eq_add_neg (1-1/(2*n)+3/2) loss, Real.rpow_add hU]
      ring
    _ ≤ (W*U^(-(327/56 : ℝ)))*U^(-loss) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = W*U^(-(327/56 : ℝ)-loss) := by rw [mul_assoc, ← Real.rpow_add hU, sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) hW.le

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedWholeMoment. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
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

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedWholeTransversal. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open Set MeasureTheory

/-- Graph node RIIE1-D2SHARP (D64 §3.6, J₂): the full cap is integrated
on one interval. Its two contributions keep an outgoing factor and the
matching-endpoint loss, respectively. -/
theorem retained_whole_j2 {u b h Y W n loss : ℝ}
    (hub : u ≤ b) (hb : b < 0) (hY : 0 ≤ Y) (hW : 0 < W)
    (hp : 0 ≤ h-2-loss) (hloss : 0 ≤ loss) :
    let U := -u
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    (∫ t in u..b, W^(-n) * (K t*(-t)^(-5/2-loss)*min 1 (Y/(-t)^h))) ≤
      2*W^(-n)*Y*U^(-h-3/2-loss) +
      2*W^(-n)*U^(-(1/2 : ℝ))*(Y/(U^h+Y))^2*(-b)^(-1-loss) := by
  intro U K
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU h
  have hd : 0 < U^h+Y := add_pos_of_pos_of_nonneg hX hY
  have hs (t : ℝ) (ht : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  have cPow (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t ht => Or.inl (hs t ht).ne')
  have cK : ContinuousOn K (Icc u b) :=
    (ContinuousOn.sqrt (continuousOn_id.neg.div_const U)).mul
      ((((cPow h).add continuousOn_const).div_const _).pow 2)
  have cCap : ContinuousOn (fun t : ℝ => min 1 (Y/(-t)^h)) (Icc u b) :=
    continuousOn_const.inf (continuousOn_const.div (cPow h)
      (fun t ht => (Real.rpow_pos_of_pos (hs t ht) h).ne'))
  let p := h-2-loss
  let q := -2-loss
  let A := 2*W^(-n)*Y*U^(-2*h-1/2)
  let B := 2*W^(-n)*U^(-(1/2 : ℝ))*(Y/(U^h+Y))^2
  have cA : ContinuousOn (fun t : ℝ => A*(-t)^p) (Icc u b) :=
    continuousOn_const.mul (cPow p)
  have cB : ContinuousOn (fun t : ℝ => B*(-t)^q) (Icc u b) :=
    continuousOn_const.mul (cPow q)
  have hpoint (t : ℝ) (ht : t ∈ Icc u b) :
      W^(-n) * (K t*(-t)^(-5/2-loss)*min 1 (Y/(-t)^h)) ≤ A*(-t)^p+B*(-t)^q := by
    have hs0 := hs t ht
    let X := (-t)^h
    let m := min 1 (Y/X)
    have hx : 0 < X := Real.rpow_pos_of_pos hs0 h
    have hm : 0 ≤ m := le_min zero_le_one (div_nonneg hY hx.le)
    have hsquare : (X+Y)^2 ≤ 2*(X^2+Y^2) := by nlinarith only [sq_nonneg (X-Y)]
    have hxM : X^2*m ≤ X*Y := by
      calc
        _ ≤ X^2*(Y/X) := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg X)
        _ = _ := by field_simp
    have hyM : Y^2*m ≤ Y^2 := by
      simpa using mul_le_mul_of_nonneg_left (min_le_left 1 (Y/X)) (sq_nonneg Y)
    have hsum : (X+Y)^2*m ≤ 2*(X*Y+Y^2) := by
      calc
        _ ≤ (2*(X^2+Y^2))*m := mul_le_mul_of_nonneg_right hsquare hm
        _ = 2*(X^2*m+Y^2*m) := by ring
        _ ≤ _ := by gcongr
    have hfrac :
        ((X+Y)/(U^h+Y))^2*m ≤ 2*(X*Y/(U^h)^2+(Y/(U^h+Y))^2) := by
      have hden : (U^h)^2 ≤ (U^h+Y)^2 :=
        pow_le_pow_left₀ hX.le (le_add_of_nonneg_right hY) 2
      have hterm := div_le_div_of_nonneg_left (mul_nonneg hx.le hY)
        (sq_pos_of_pos hX) hden
      calc
        _ = ((X+Y)^2*m)/(U^h+Y)^2 := by rw [div_pow]; ring
        _ ≤ 2*(X*Y+Y^2)/(U^h+Y)^2 := div_le_div_of_nonneg_right hsum (sq_nonneg _)
        _ = 2*(X*Y/(U^h+Y)^2+(Y/(U^h+Y))^2) := by rw [div_pow]; ring
        _ ≤ _ := by gcongr
    calc
      _ = (W^(-n)*Real.sqrt ((-t)/U)*(-t)^(-5/2-loss)) *
          (((X+Y)/(U^h+Y))^2*m) := by dsimp only [X,m,K]; ring
      _ ≤ (W^(-n)*Real.sqrt ((-t)/U)*(-t)^(-5/2-loss)) *
          (2*(X*Y/(U^h)^2+(Y/(U^h+Y))^2)) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := by
        have hp' : (-t)^p = (-t)^(1/2 : ℝ)*(-t)^h*(-t)^(-5/2-loss) := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
          congr 1
          dsimp [p]
          ring
        have hq' : (-t)^q = (-t)^(1/2 : ℝ)*(-t)^(-5/2-loss) := by
          rw [← Real.rpow_add hs0]
          congr 1
          dsimp [q]
          ring
        have hu' : U^(-2*h-1/2) = (U^(1/2 : ℝ))⁻¹*((U^h)^2)⁻¹ := by
          rw [← Real.rpow_mul_natCast hU.le, Nat.cast_ofNat, ← Real.rpow_neg hU.le,
            ← Real.rpow_neg hU.le, ← Real.rpow_add hU]
          congr 1
          ring
        dsimp only [A,B,X]
        rw [Real.sqrt_eq_rpow, Real.div_rpow hs0.le hU.le, hu', hp', hq', Real.rpow_neg hU.le]
        ring
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hu : (∫ t in u..b, (-t)^p) ≤ U^(p+1) :=
    (negative_power_integral_upper (a := u) (p := p) (by dsimp [p]; linarith) hb.le).trans
      (div_le_self (by positivity) (by dsimp [p]; linarith))
  have hl : (∫ t in u..b, (-t)^q) ≤ (-b)^(q+1) :=
    (negative_power_integral_lower_endpoint hub hb (p := q) (by dsimp [q]; linarith)).trans
      (div_le_self (Real.rpow_nonneg (neg_pos.mpr hb).le _) (by dsimp [q]; linarith))
  calc
    _ ≤ ∫ t in u..b, A*(-t)^p+B*(-t)^q :=
      intervalIntegral.integral_mono_on hub
        ((continuousOn_const.mul ((cK.mul (cPow _)).mul cCap)).intervalIntegrable_of_Icc hub)
        ((cA.add cB).intervalIntegrable_of_Icc hub) hpoint
    _ = A*(∫ t in u..b, (-t)^p)+B*(∫ t in u..b, (-t)^q) := by
      rw [intervalIntegral.integral_add (cA.intervalIntegrable_of_Icc hub)
        (cB.intervalIntegrable_of_Icc hub), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    _ ≤ A*U^(p+1)+B*(-b)^(q+1) :=
      add_le_add (mul_le_mul_of_nonneg_left hu hA) (mul_le_mul_of_nonneg_left hl hB)
    _ = _ := by
      dsimp only [A,B]
      rw [mul_assoc (2*W^(-n)*Y), ← Real.rpow_add hU,
        show -2*h-1/2+(p+1) = -h-3/2-loss by dsimp [p]; ring,
        show q+1 = -1-loss by dsimp [q]; ring]

/-- Graph node RIIE1-D2SHARP (review C-AQ, J₂):
retain the transversal loss on the outgoing contribution and absorb the
remaining matching-endpoint power using the source strip width. -/
theorem retained_whole_j2_sharp {n u b W Ccurve Cwidth loss outLoss : ℝ}
    (hn : 4 ≤ n) (hub : u ≤ b) (hb : b < 0) (hU1 : -u ≤ 1)
    (hW : 0 < W) (hW1 : W ≤ 1) (hC : 0 < Ccurve) (hWidth : 0 < Cwidth)
    (hloss : 0 ≤ loss) (hloss1 : loss ≤ 1/8) (hout : outLoss ≤ 1/8) :
    let U := -u
    let h := 3-1/(2*n)
    let beta := h/(2*n)
    let Y := W^(2*n-1)
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    W ≤ Ccurve*(-b)^beta →
    W ≤ Cwidth*U^beta →
    W^(-outLoss) *
      (∫ t in u..b, W^(-n) * (K t*(-t)^(-5/2-loss)*min 1 (Y/(-t)^h))) ≤
      (2+2*Ccurve^((1+loss)/beta)*Cwidth^(n-3))*W*U^(-(25/4 : ℝ)) := by
  intro U h beta Y K hcurve hwidth
  have hn0 : 0 < n := by linarith
  have hhLower : 23/8 ≤ h := by
    have hi : 1/(2*n) ≤ (1/8 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [h]
    linarith
  have hhUpper : h ≤ 3 := by
    dsimp [h]
    exact sub_le_self _ (by positivity)
  have hh : 0 < h := by linarith
  have hbeta : 0 < beta := div_pos hh (by positivity)
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU h
  have hY : 0 < Y := Real.rpow_pos_of_pos hW _
  have hb0 : 0 < -b := neg_pos.mpr hb
  let e := (1+loss)/beta
  have heUpper : e ≤ n := by
    unfold e beta
    rw [div_div_eq_mul_div]
    apply (div_le_iff₀ hh).mpr
    have h1 := mul_le_mul_of_nonneg_right hloss1 (show 0 ≤ 2*n by positivity)
    have h2 := mul_le_mul_of_nonneg_left hhLower hn0.le
    linarith
  have hEndpoint := retained_curve_endpoint_loss (neg_pos.mpr hb) hW hbeta hC
    (show 0 ≤ 1+loss by linarith) hcurve
  have he : (-b)^(-1-loss) ≤ Ccurve^e*W^(-e) := by
    have heq : (-1-loss : ℝ) = -(1+loss) := by ring
    calc
      _ = (-b)^(-(1+loss)) := congrArg (fun z : ℝ => (-b)^z) heq
      _ ≤ _ := by simpa only [e, neg_div] using hEndpoint
  have hratio : Y/(U^h+Y) ≤ Y/U^h :=
    div_le_div_of_nonneg_left hY.le hX (le_add_of_nonneg_right hY.le)
  have hratioSq := pow_le_pow_left₀
    (div_nonneg hY.le (add_pos hX hY).le) hratio 2
  have hfloat : W^(n-1-outLoss) ≤ W := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hW hW1 (show 1 ≤ n-1-outLoss by linarith)
  have hfirst :
      W^(-outLoss)*(2*W^(-n)*Y*U^(-h-3/2-loss)) ≤ 2*W*U^(-(25/4 : ℝ)) := by
    calc
      _ = 2*W^(n-1-outLoss)*U^(-h-3/2-loss) := by
        dsimp only [Y]
        rw [show n-1-outLoss = (-outLoss)+(-n+(2*n-1)) by ring,
          Real.rpow_add hW, Real.rpow_add hW]
        ring
      _ ≤ _ := by
        have hh' := Real.rpow_le_rpow_of_exponent_ge hU hU1
          (show -(25/4 : ℝ) ≤ -h-3/2-loss by linarith)
        gcongr
  have hwidth' := retained_width_with_loss (inLoss := 0) (outLoss := 0)
    hn hU hU1 hW hWidth (by linarith)
    (by simpa only [beta,h, show 1-1/(2*n)+2 = 3-1/(2*n) by ring] using hwidth)
    (by norm_num)
  have hwidth'' : W^(n-2)*U^(-2*h-1/2) ≤ Cwidth^(n-3)*W*U^(-(25/4 : ℝ)) := by
    simpa only [sub_zero,h,show -2*(1-1/(2*n))-9/2 = -2*(3-1/(2*n))-1/2 by ring]
      using hwidth'
  have hsecond :
      W^(-outLoss)*(2*W^(-n)*U^(-(1/2 : ℝ))*(Y/(U^h+Y))^2*(-b)^(-1-loss)) ≤
      2*Ccurve^e*Cwidth^(n-3)*W*U^(-(25/4 : ℝ)) := by
    calc
      _ ≤ W^(-outLoss)*(2*W^(-n)*U^(-(1/2 : ℝ))*(Y/U^h)^2*(Ccurve^e*W^(-e))) := by
        gcongr
      _ = (2*Ccurve^e)*(W^(3*n-2-e-outLoss)*U^(-2*h-1/2)) := by
        dsimp only [Y]
        rw [div_pow, ← Real.rpow_mul_natCast hW.le, ← Real.rpow_mul_natCast hU.le,
          Nat.cast_ofNat,div_eq_mul_inv (W^((2*n-1)*2)),← Real.rpow_neg hU.le,
          show 3*n-2-e-outLoss = -outLoss + (-n + ((2*n-1)*2 + -e)) by ring,
          show -2*h-1/2 = -(1/2 : ℝ)+ -(h*2) by ring,
          Real.rpow_add hU,Real.rpow_add hW,Real.rpow_add hW,Real.rpow_add hW]
        ring
      _ ≤ (2*Ccurve^e)*(W^(n-2)*U^(-2*h-1/2)) := by
        have hw := Real.rpow_le_rpow_of_exponent_ge hW hW1
          (show n-2 ≤ 3*n-2-e-outLoss by linarith)
        gcongr
      _ ≤ _ := (mul_le_mul_of_nonneg_left hwidth'' (by positivity)).trans_eq (by ring)
  have hm := retained_whole_j2 (h := h) (n := n) hub hb hY.le hW (by linarith) hloss
  refine (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hW.le _)).trans ?_
  rw [mul_add]
  exact (add_le_add hfirst hsecond).trans_eq (by ring)

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedWholeCubic. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open Set MeasureTheory

private theorem cubic_transition_integral {u b h Y : ℝ}
    (hub : u ≤ b) (hb : b < 0) (hh : 0 < h) (hY : 0 < Y) :
    (∫ t in u..b, (-t)^(h-1)/(((-t)^h+Y)^2)) ≤ 1/(h*Y) := by
  have ht (t : ℝ) (hm : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (hm.2.trans_lt hb)
  have hd (t : ℝ) (hm : t ∈ Icc u b) : 0 < (-t)^h+Y :=
    add_pos (Real.rpow_pos_of_pos (ht t hm) h) hY
  let f := fun t : ℝ => (h*((-t)^h+Y))⁻¹
  have hderiv (t : ℝ) (hm : t ∈ Icc u b) :
      HasDerivAt f ((-t)^(h-1)/(((-t)^h+Y)^2)) t := by
    have hbase := ((hasDerivAt_id t).neg.rpow_const (p := h) (Or.inl (ht t hm).ne')).add_const Y
    convert (hbase.const_mul h).inv (mul_pos hh (hd t hm)).ne' using 1
    · funext z
      simp [f, id, mul_add]
    · simp only [Pi.neg_apply, id_eq, neg_one_mul]
      field_simp [(hd t hm).ne',hh.ne']
      <;> ring
  have hcont (p : ℝ) : ContinuousOn (fun t : ℝ => (-t)^p) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t hm => Or.inl (ht t hm).ne')
  have hc : ContinuousOn (fun t : ℝ => (-t)^(h-1)/(((-t)^h+Y)^2)) (Icc u b) :=
    (hcont (h-1)).div (((hcont h).add continuousOn_const).pow 2)
      (fun t hm => (pow_pos (hd t hm) 2).ne')
  have hIntegrable := hc.intervalIntegrable_of_Icc (μ := volume) hub
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t hm => hderiv t (by simpa only [uIcc_of_le hub] using hm)) hIntegrable]
  have h0 : 0 ≤ f u := inv_nonneg.mpr (mul_pos hh (hd u ⟨le_rfl,hub⟩)).le
  refine (sub_le_self _ h0).trans ?_
  dsimp only [f]
  rw [one_div]
  exact inv_anti₀ (mul_pos hh hY)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg (neg_pos.mpr hb).le h)) hh.le)

private theorem cap_le_twice_fraction {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min 1 (y/x) ≤ 2*(y/(x+y)) := by
  rcases le_total y x with h | h
  · refine (min_le_right _ _).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ hx (add_pos hx hy)]
    nlinarith only [mul_nonneg hy.le (sub_nonneg.mpr h)]
  · refine (min_le_left _ _).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (add_pos hx hy)]
    linarith

/-- Graph node RIIE1-D2SHARP (review C-AQ, cubic J₃):
integrate the two complementary caps using the primitive of the
transition denominator. Both sides of the transition are covered by
one bound. -/
theorem retained_whole_j3_cubic {u b h Y W n loss : ℝ}
    (hub : u ≤ b) (hb : b < 0) (hh : 1 ≤ h) (hY : 0 < Y) (hW : 0 < W)
    (hloss : 0 ≤ loss) :
    let U := -u
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    (∫ t in u..b, K t*(W^(-3*n)*(-t)^(-3/2-loss) *
      min 1 ((-t)^h/Y)*(min 1 (Y/(-t)^h))^3)) ≤
      16*W^(-3*n)*U^(-(1/2 : ℝ))*(Y/(U^h+Y))^2*(-b)^(-loss) := by
  intro U K
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hD : 0 < U^h+Y := add_pos (Real.rpow_pos_of_pos hU h) hY
  have ht (t : ℝ) (hm : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (hm.2.trans_lt hb)
  have hcont (p : ℝ) : ContinuousOn (fun t : ℝ => (-t)^p) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t hm => Or.inl (ht t hm).ne')
  have hK : ContinuousOn K (Icc u b) :=
    (ContinuousOn.sqrt (continuousOn_id.neg.div_const U)).mul
      ((((hcont h).add continuousOn_const).div_const _).pow 2)
  have hCap1 : ContinuousOn (fun t : ℝ => min 1 ((-t)^h/Y)) (Icc u b) :=
    continuousOn_const.inf ((hcont h).div_const Y)
  have hCap2 : ContinuousOn (fun t : ℝ => min 1 (Y/(-t)^h)) (Icc u b) :=
    continuousOn_const.inf (continuousOn_const.div (hcont h)
      (fun t hm => (Real.rpow_pos_of_pos (ht t hm) h).ne'))
  have hRat : ContinuousOn (fun t : ℝ => (-t)^(h-1)/(((-t)^h+Y)^2)) (Icc u b) :=
    (hcont _).div (((hcont h).add continuousOn_const).pow 2)
      (fun t hm => (pow_pos (add_pos (Real.rpow_pos_of_pos (ht t hm) h) hY) 2).ne')
  let C := 16*W^(-3*n)*U^(-(1/2 : ℝ))*Y^3*(-b)^(-loss)/(U^h+Y)^2
  have hb0 : 0 < -b := neg_pos.mpr hb
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∫ t in u..b, C*((-t)^(h-1)/(((-t)^h+Y)^2)) := by
      refine intervalIntegral.integral_mono_on hub
        ((hK.mul (((continuousOn_const.mul (hcont _)).mul hCap1).mul (hCap2.pow 3))).intervalIntegrable_of_Icc hub)
        ((continuousOn_const.mul hRat).intervalIntegrable_of_Icc hub) ?_
      intro t hm
      have hs := ht t hm
      let X := (-t)^h
      have hx : 0 < X := Real.rpow_pos_of_pos hs h
      have hcap : min 1 (X/Y)*(min 1 (Y/X))^3 ≤
          (2*(X/(X+Y)))*(2*(Y/(X+Y)))^3 := by
        have h1 := cap_le_twice_fraction hY hx
        rw [add_comm Y X] at h1
        have h2 := cap_le_twice_fraction hx hY
        exact mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 3) (by positivity) (by positivity)
      have hl : (-t)^(-loss) ≤ (-b)^(-loss) :=
        Real.rpow_le_rpow_of_nonpos (neg_pos.mpr hb) (neg_le_neg hm.2) (neg_nonpos.mpr hloss)
      calc
        _ = (K t*(W^(-3*n)*(-t)^(-3/2-loss)))*
            (min 1 (X/Y)*(min 1 (Y/X))^3) := by dsimp only [X]; ring
        _ ≤ (K t*(W^(-3*n)*(-t)^(-3/2-loss)))*
            ((2*(X/(X+Y)))*(2*(Y/(X+Y)))^3) := mul_le_mul_of_nonneg_left hcap (by
              dsimp only [K]; positivity)
        _ = (16*W^(-3*n)*U^(-(1/2 : ℝ))*Y^3/(U^h+Y)^2) *
            (((-t)^(h-1)/(X+Y)^2)*(-t)^(-loss)) := by
          have hp : (-t)^(1/2 : ℝ)*(-t)^(-3/2-loss)*X =
              (-t)^(h-1)*(-t)^(-loss) := by
            dsimp only [X]
            rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
            congr 1
            ring
          dsimp only [K]
          rw [Real.sqrt_eq_rpow, Real.div_rpow hs.le hU.le, Real.rpow_neg hU.le]
          change (((-t)^(1/2 : ℝ)/U^(1/2 : ℝ))*((X+Y)/(U^h+Y))^2 *
            (W^(-3*n)*(-t)^(-3/2-loss))) * ((2*(X/(X+Y)))*(2*(Y/(X+Y)))^3) = _
          calc
            _ = (16*W^(-3*n)/(U^(1/2 : ℝ)*(U^h+Y)^2)) * (Y^3/(X+Y)^2) *
                ((-t)^(1/2 : ℝ)*(-t)^(-3/2-loss)*X) := by
              have hdX := (add_pos hx hY).ne'
              have hRoot := (Real.rpow_pos_of_pos hU (1/2 : ℝ)).ne'
              field_simp [hdX, hD.ne', hRoot]
              <;> ring
            _ = _ := by rw [hp]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
        _ ≤ _ := by
          dsimp only [C]
          calc
            _ ≤ (16*W^(-3*n)*U^(-(1/2 : ℝ))*Y^3/(U^h+Y)^2) *
                (((-t)^(h-1)/(X+Y)^2)*(-b)^(-loss)) := by gcongr
            _ = _ := by dsimp only [X]; ring
    _ ≤ C*(1/(h*Y)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (cubic_transition_integral hub hb (by linarith) hY) hC
    _ ≤ C*(1/Y) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact one_div_le_one_div_of_le hY (by simpa using mul_le_mul_of_nonneg_right hh hY.le)
    _ = _ := by dsimp only [C]; field_simp [hY.ne',hD.ne']

/-- Graph node RIIE1-D2SHARP (review C-AQ, cubic J₃):
the matching curve and the strip width absorb the endpoint loss and
leave one outgoing power in the cubic remainder. -/
theorem retained_whole_j3_cubic_sharp {n u b W Ccurve Cwidth loss outLoss : ℝ}
    (hn : 4 ≤ n) (hub : u ≤ b) (hb : b < 0) (hU1 : -u ≤ 1)
    (hW : 0 < W) (hC : 0 < Ccurve) (hWidth : 0 < Cwidth)
    (hloss : 0 ≤ loss) (hout : outLoss ≤ 1/8) :
    let U := -u
    let h := 3-1/(2*n)
    let beta := h/(2*n)
    let Y := W^(2*n-1)
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    loss ≤ beta/8 →
    W ≤ Ccurve*(-b)^beta →
    W ≤ Cwidth*U^beta →
    W^(-outLoss) *
      (∫ t in u..b, K t*(W^(-3*n)*(-t)^(-3/2-loss) *
        min 1 ((-t)^h/Y)*(min 1 (Y/(-t)^h))^3)) ≤
      (16*Ccurve^(loss/beta)*Cwidth^(n-3-(outLoss+loss/beta))) *
        W*U^(-(25/4 : ℝ)) := by
  intro U h beta Y K hloss1 hcurve hwidth
  have hn0 : 0 < n := by linarith
  have hhLower : 23/8 ≤ h := by
    have hi : 1/(2*n) ≤ (1/8 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [h]
    linarith
  have hhUpper : h ≤ 3 := by
    dsimp [h]
    exact sub_le_self _ (by positivity)
  have hh : 0 < h := by linarith
  have hbeta : 0 < beta := div_pos hh (by positivity)
  have hbeta_le : beta ≤ 3/8 := by
    dsimp [beta]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hU : 0 < U := neg_pos.mpr (hub.trans_lt hb)
  have hb0 : 0 < -b := neg_pos.mpr hb
  have hX : 0 < U^h := Real.rpow_pos_of_pos hU h
  have hY : 0 < Y := Real.rpow_pos_of_pos hW _
  let e := loss/beta
  have heUpper : e ≤ 1/8 :=
    (div_le_iff₀ hbeta).mpr (by linarith)
  have he : (-b)^(-loss) ≤ Ccurve^e*W^(-e) := by
    simpa only [e,neg_div] using retained_curve_endpoint_loss hb0 hW hbeta hC hloss hcurve
  have hratio : Y/(U^h+Y) ≤ Y/U^h :=
    div_le_div_of_nonneg_left hY.le hX (le_add_of_nonneg_right hY.le)
  have hratioSq := pow_le_pow_left₀
    (div_nonneg hY.le (add_pos hX hY).le) hratio 2
  have hcost : (0 : ℝ)+beta*(outLoss+e) ≤ 23/64 := by
    have h1 := mul_le_mul_of_nonneg_left (show outLoss+e ≤ 1/4 by linarith) hbeta.le
    linarith
  have hwidth' := retained_width_with_loss (inLoss := 0) (outLoss := outLoss+e)
    hn hU hU1 hW hWidth (by linarith)
    (by simpa only [beta,h, show 1-1/(2*n)+2 = 3-1/(2*n) by ring] using hwidth)
    (by simpa only [beta,h, show 1-1/(2*n)+2 = 3-1/(2*n) by ring] using hcost)
  have hwidth'' :
      W^(n-2-(outLoss+e))*U^(-2*h-1/2) ≤
      Cwidth^(n-3-(outLoss+e))*W*U^(-(25/4 : ℝ)) := by
    simpa only [sub_zero,h,show -2*(1-1/(2*n))-9/2 = -2*(3-1/(2*n))-1/2 by ring]
      using hwidth'
  have hm := retained_whole_j3_cubic (n := n) hub hb (show 1 ≤ h by linarith) hY hW hloss
  calc
    _ ≤ W^(-outLoss)*(16*W^(-3*n)*U^(-(1/2 : ℝ))*(Y/(U^h+Y))^2*(-b)^(-loss)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ W^(-outLoss)*(16*W^(-3*n)*U^(-(1/2 : ℝ))*(Y/U^h)^2*(Ccurve^e*W^(-e))) := by
      gcongr
    _ = (16*Ccurve^e)*(W^(n-2-(outLoss+e))*U^(-2*h-1/2)) := by
      dsimp only [Y]
      rw [div_pow, ← Real.rpow_mul_natCast hW.le, ← Real.rpow_mul_natCast hU.le,
        Nat.cast_ofNat,div_eq_mul_inv (W^((2*n-1)*2)),← Real.rpow_neg hU.le,
        show n-2-(outLoss+e) = -outLoss+(-3*n+((2*n-1)*2 + -e)) by ring,
        show -2*h-1/2 = -(1/2 : ℝ)+ -(h*2) by ring,
        Real.rpow_add hU,Real.rpow_add hW,Real.rpow_add hW,Real.rpow_add hW]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hwidth'' (by positivity)).trans_eq (by ring)

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.RiiEps.RetainedSaturationSplit. -/
namespace CriticalCollapse.RiiEps.FirstStripD2
open Set MeasureTheory

/-- Graph node RIIE1-D2SHARP (D64 §3.6): clip the saturation threshold to
the actual characteristic. Each nondegenerate segment lies in the corresponding
weight range. A degenerate segment has zero integral. -/
theorem retained_split_at_saturation {u b h Y : ℝ} (hu : u ≤ b) (hb : b < 0)
    (hh : 0 < h) (hY : 0 ≤ Y) :
    let c := max u (min b (-(Y^(1/h))))
    c ∈ Icc u b ∧
    (u < c → ∀ t ∈ Icc u c, Y ≤ (-t)^h) ∧
    (c < b → ∀ t ∈ Icc c b, (-t)^h ≤ Y) ∧
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc u b) →
      (∫ t in u..b, f t) = (∫ t in u..c, f t) + ∫ t in c..b, f t := by
  intro c
  let s := Y^(1/h)
  have hs : 0 ≤ s := Real.rpow_nonneg hY _
  have hy : s^h = Y := by
    rw [show s = Y^(1/h) by rfl, ← Real.rpow_mul hY,
      show 1/h*h = 1 by field_simp, Real.rpow_one]
  have huc : u ≤ c := le_max_left _ _
  have hcb : c ≤ b := max_le hu (min_le_left _ _)
  refine ⟨⟨huc,hcb⟩,?_,?_,?_⟩
  · intro hc t ht
    have hcm : c ≤ -s := by
      rcases le_total u (min b (-s)) with hm | hm
      · change max u (min b (-s)) ≤ -s
        rw [max_eq_right hm]
        exact min_le_right _ _
      · have he : c = u := max_eq_left hm
        exact (hc.ne he.symm).elim
    have hts : t ≤ -s := ht.2.trans hcm
    rw [← hy]
    exact Real.rpow_le_rpow hs (by linarith) hh.le
  · intro hc t ht
    have hcut : -s ≤ c := by
      rcases le_total (-s) b with hs' | hs'
      · exact (le_min hs' le_rfl).trans (le_max_right _ _)
      · have he : min b (-s) = b := min_eq_left hs'
        exact (not_lt_of_ge (he ▸ le_max_right u (min b (-s))) hc).elim
    rw [← hy]
    exact Real.rpow_le_rpow (neg_pos.mpr (ht.2.trans_lt hb)).le (by linarith [ht.1]) hh.le
  · intro f hf
    have hleft : IntervalIntegrable f volume u c := (hf.mono (Icc_subset_Icc le_rfl hcb)).intervalIntegrable_of_Icc huc
    have hright : IntervalIntegrable f volume c b := (hf.mono (Icc_subset_Icc huc le_rfl)).intervalIntegrable_of_Icc hcb
    exact (intervalIntegral.integral_add_adjacent_intervals hleft hright).symm

/-- Graph node RIIE1-D2SHARP (D64 §3.6, J₄ V-free term):
the propagator ratio is at most one throughout the characteristic.
The incoming power loss is integrated directly across both ranges. -/
theorem retained_j4_pure {u b a Y loss : ℝ}
    (hu : u ≤ b) (hb : b < 0) (ha : 7/8 ≤ a)
    (hY : 0 ≤ Y) (hloss : loss ≤ 1/8) :
    let U := -u
    let h := a+2
    let K := fun t : ℝ => Real.sqrt ((-t)/U)*(((-t)^h+Y)/(U^h+Y))^2
    (∫ t in u..b, K t*(-t)^(a-2-loss)) ≤ 4*U^(a-1-loss) := by
  intro U h K
  have hU : 0 < U := neg_pos.mpr (hu.trans_lt hb)
  have hD : 0 < U^h+Y := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _) hY
  have ht (t : ℝ) (hm : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (hm.2.trans_lt hb)
  have hpow (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t hm => Or.inl (ht t hm).ne')
  have hK : ContinuousOn K (Icc u b) :=
    (ContinuousOn.sqrt (continuousOn_id.neg.div_const U)).mul
      ((((hpow h).add continuousOn_const).div_const _).pow 2)
  have hUinv := Real.rpow_nonneg hU.le (-(1/2 : ℝ))
  let q := a-3/2-loss
  have hq : (1/4 : ℝ) ≤ q+1 := by dsimp only [q]; linarith
  calc
    _ ≤ ∫ t in u..b, U^(-(1/2 : ℝ))*(-t)^q := by
      refine intervalIntegral.integral_mono_on hu
        ((hK.mul (hpow _)).intervalIntegrable_of_Icc hu)
        ((continuousOn_const.mul (hpow _)).intervalIntegrable_of_Icc hu) ?_
      intro t hm
      have ht0 := ht t hm
      have hsU : -t ≤ U := neg_le_neg hm.1
      have hh : 0 ≤ h := by dsimp only [h]; linarith
      have hz : 0 ≤ ((-t)^h+Y)/(U^h+Y) :=
        div_nonneg (add_nonneg (Real.rpow_nonneg ht0.le _) hY) hD.le
      have hz' : ((-t)^h+Y)/(U^h+Y) ≤ 1 :=
        (div_le_one hD).mpr (add_le_add (Real.rpow_le_rpow ht0.le hsU hh) le_rfl)
      have hk : K t ≤ Real.sqrt ((-t)/U) := by
        simpa only [one_pow, mul_one] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' 2) (Real.sqrt_nonneg ((-t)/U))
      calc
        _ ≤ Real.sqrt ((-t)/U)*(-t)^(a-2-loss) :=
          mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg ht0.le _)
        _ = _ := by
          rw [Real.sqrt_eq_rpow, Real.div_rpow ht0.le hU.le, Real.rpow_neg hU.le,
            show q = 1/2+(a-2-loss) by dsimp only [q]; ring, Real.rpow_add ht0]
          ring
    _ ≤ U^(-(1/2 : ℝ))*(U^(q+1)/(q+1)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (negative_power_integral_upper (by linarith) hb.le) hUinv
    _ ≤ U^(-(1/2 : ℝ))*(4*U^(q+1)) := by
      apply mul_le_mul_of_nonneg_left _ hUinv
      apply (div_le_iff₀ (show 0 < q+1 by linarith)).mpr
      nlinarith only [mul_nonneg (Real.rpow_nonneg hU.le (q+1))
        (show 0 ≤ 4*(q+1)-1 by linarith)]
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hU, show -(1/2 : ℝ)+(q+1) = a-1-loss by
        dsimp only [q]; ring]

end CriticalCollapse.RiiEps.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Moments. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.RiiEps.FirstStripD2

open Set MeasureTheory RiiEps

/-- The sharp integrals of the first three C-AQ source terms with the model propagator.
Only the outgoing terms pay the outgoing power loss. -/
theorem d2sharp_forcing_integral {n loss outLoss Cw : ℝ}
    (hn : 4 ≤ n) (hCw : 0 < Cw) (hloss : 0 ≤ loss) (hout : outLoss ≤ 1/8) :
    let h := 3-1/(2*n)
    let β := h/(2*n)
    loss ≤ β/8 →
    ∃ C > 0, ∀ u b W : ℝ, u ≤ b → b < 0 → -u ≤ 1 → 0 < W → W ≤ 1 →
      W ≤ Cw*(-b)^β → W ≤ Cw*(-u)^β →
      let Y := W^(2*n-1)
      let M := fun t : ℝ => Real.sqrt ((-t)/(-u))*(((-t)^h+Y)/((-u)^h+Y))^2
      let J := fun t : ℝ => (-t)^(-3-loss) +
        W^(-outLoss)*(W^(-n)*((-t)^(-5/2-loss)*min 1 (Y/(-t)^h)))+
        W^(-outLoss)*(W^(-3*n)*(-t)^(-3/2-loss)*
          min 1 ((-t)^h/Y)*(min 1 (Y/(-t)^h))^3)
      ContinuousOn J (Icc u b) ∧
      (∫ t in u..b, M t * J t) ≤ C*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
  intro h β hsmall
  let C₁ := 2*Cw^((3/2+loss)/β)
  let C₂ := 2+2*Cw^((1+loss)/β)*Cw^(n-3)
  let C₃ := 16*Cw^(loss/β)*Cw^(n-3-(outLoss+loss/β))
  let C := 2+C₁+C₂+C₃
  have hn0 : 0 < n := by linarith
  have hβ1 : β ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*n)).2
    dsimp [h]
    linarith [show 0 ≤ 1/(2*n) by positivity]
  have hloss8 : loss ≤ 1/8 := by linarith
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp [C₃]; positivity
  refine ⟨C,by dsimp only [C]; linarith,?_⟩
  intro u b W hub hb hu1 hW hW1 hcurve hwidth Y M J
  have hU : 0 < -u := neg_pos.mpr (hub.trans_lt hb)
  have hs (t : ℝ) (ht : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  have cp (q : ℝ) : ContinuousOn (fun t : ℝ => (-t)^q) (Icc u b) :=
    continuousOn_id.neg.rpow_const (fun t ht => Or.inl (hs t ht).ne')
  have cM : ContinuousOn M (Icc u b) :=
    (continuousOn_id.neg.div_const _).sqrt.mul
      ((((cp h).add continuousOn_const).div_const _).pow 2)
  have cIn : ContinuousOn (fun t : ℝ => min 1 ((-t)^h/Y)) (Icc u b) :=
    continuousOn_const.inf ((cp h).div_const _)
  have cOut : ContinuousOn (fun t : ℝ => min 1 (Y/(-t)^h)) (Icc u b) :=
    continuousOn_const.inf (continuousOn_const.div (cp h)
      (fun t ht => (Real.rpow_pos_of_pos (hs t ht) _).ne'))
  let J₁ := fun t : ℝ => M t*(-t)^(-3-loss)
  let J₂ := fun t : ℝ => W^(-n)*(M t*(-t)^(-5/2-loss)*min 1 (Y/(-t)^h))
  let J₃ := fun t : ℝ => M t*(W^(-3*n)*(-t)^(-3/2-loss)*
    min 1 ((-t)^h/Y)*(min 1 (Y/(-t)^h))^3)
  have cJ₁ : ContinuousOn J₁ (Icc u b) := cM.mul (cp _)
  have cJ₂ : ContinuousOn J₂ (Icc u b) :=
    continuousOn_const.mul ((cM.mul (cp _)).mul cOut)
  have cJ₃ : ContinuousOn J₃ (Icc u b) :=
    cM.mul (((continuousOn_const.mul (cp _)).mul cIn).mul (cOut.pow 3))
  have cJ : ContinuousOn J (Icc u b) :=
    ((cp _).add (continuousOn_const.mul (continuousOn_const.mul ((cp _).mul cOut)))).add
      (continuousOn_const.mul (((continuousOn_const.mul (cp _)).mul cIn).mul (cOut.pow 3)))
  have h₁ : (∫ t in u..b, J₁ t) ≤ 2*(-u)^(-2-loss)+C₁*W*(-u)^(-(25/4 : ℝ)) :=
    retained_whole_j1_sharp hn hub hb hu1 hW hW1 hCw hloss hloss8 hcurve
  have h₂ : W^(-outLoss)*(∫ t in u..b, J₂ t) ≤ C₂*W*(-u)^(-(25/4 : ℝ)) :=
    retained_whole_j2_sharp hn hub hb hu1 hW hW1 hCw hCw hloss hloss8 hout hcurve hwidth
  have h₃ : W^(-outLoss)*(∫ t in u..b, J₃ t) ≤ C₃*W*(-u)^(-(25/4 : ℝ)) :=
    retained_whole_j3_cubic_sharp hn hub hb hu1 hW hCw hCw hloss hout hsmall hcurve hwidth
  refine ⟨cJ,?_⟩
  have eJ : (fun t => M t*J t) =
      fun t => (J₁ t+W^(-outLoss)*J₂ t)+W^(-outLoss)*J₃ t := by
    funext t
    dsimp only [J,J₁,J₂,J₃]
    ring
  have i₁ : IntervalIntegrable J₁ volume u b := cJ₁.intervalIntegrable_of_Icc hub
  have i₂ : IntervalIntegrable (fun t => W^(-outLoss)*J₂ t) volume u b :=
    (cJ₂.const_mul (W^(-outLoss))).intervalIntegrable_of_Icc hub
  have i₃ : IntervalIntegrable (fun t => W^(-outLoss)*J₃ t) volume u b :=
    (cJ₃.const_mul (W^(-outLoss))).intervalIntegrable_of_Icc hub
  simp only [eJ]
  rw [intervalIntegral.integral_add (i₁.add i₂) i₃,intervalIntegral.integral_add i₁ i₂]
  simp only [intervalIntegral.integral_const_mul]
  calc
    _ ≤ (2*(-u)^(-2-loss)+C₁*W*(-u)^(-(25/4 : ℝ)))+
          C₂*W*(-u)^(-(25/4 : ℝ))+C₃*W*(-u)^(-(25/4 : ℝ)) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = 2*(-u)^(-2-loss)+(C₁+C₂+C₃)*(W*(-u)^(-(25/4 : ℝ))) := by ring
    _ ≤ C*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
      have h₄ : 2 ≤ C := by dsimp only [C]; linarith
      have h₅ : C₁+C₂+C₃ ≤ C := by dsimp only [C]; linarith
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h₄ (by positivity))
        (mul_le_mul_of_nonneg_right h₅ (by positivity))

end CriticalCollapse.Cond.FirstStripD2
