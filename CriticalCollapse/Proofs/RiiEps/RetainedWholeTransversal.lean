module

public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals
public import CriticalCollapse.Proofs.RiiEps.RetainedWidthLoss

@[expose] public section

namespace CriticalCollapse.RiiEps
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

end CriticalCollapse.RiiEps
