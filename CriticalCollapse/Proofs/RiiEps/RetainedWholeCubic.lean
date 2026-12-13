module

public import CriticalCollapse.Proofs.RiiEps.RealBulkIntegrals
public import CriticalCollapse.Proofs.RiiEps.RetainedWidthLoss

@[expose] public section

namespace CriticalCollapse.RiiEps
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

end CriticalCollapse.RiiEps
