module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.Cancellation

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set

/-- Fixed-u elementary logarithmic third jet used in arXiv v1 L.1864--1810.
The power parameter is real; every derivative is within V<0. -/
theorem log_power_third {s N V : ℝ} (hs : 0 < s) (hV : V < 0) :
    iteratedDerivWithin 3 (fun W : ℝ => Real.log (s+(-W)^N)) (Iio 0) V =
      -N*(N-1)*(N-2)*(-V)^N/((-V)^3*(s+(-V)^N))+
      3*N^2*(N-1)*((-V)^N)^2/((-V)^3*(s+(-V)^N)^2)-
      2*N^3*((-V)^N)^3/((-V)^3*(s+(-V)^N)^3) := by
  let g0 := fun W : ℝ => Real.log (s+(-W)^N)
  let g1 := fun W : ℝ => -N*(-W)^N/((-W)*(s+(-W)^N))
  let g2 := fun W : ℝ => N*(N-1)*(-W)^N/((-W)^2*(s+(-W)^N))-
    N^2*((-W)^N)^2/((-W)^2*(s+(-W)^N)^2)
  have hd (W : ℝ) (hW : W < 0) (a : ℝ) :
      HasDerivAt (fun x : ℝ => (-x)^a) (-a*(-W)^(a-1)) W := by
    convert (((hasDerivAt_id W).neg).rpow_const (p:=a) (Or.inl (by linarith : -W ≠ 0))) using 1 <;> simp only [Pi.neg_apply,id_eq] <;> ring
  have hp (W : ℝ) (hW : W < 0) : s+(-W)^N ≠ 0 := by
    have := Real.rpow_pos_of_pos (neg_pos.mpr hW) N
    positivity
  have hdN (W : ℝ) (hW : W < 0) :
      HasDerivAt (fun x : ℝ => (-x)^N) (-N*(-W)^N/(-W)) W := by
    convert hd W hW N using 1
    rw [Real.rpow_sub (neg_pos.mpr hW),Real.rpow_one]
    ring
  have h01 (W : ℝ) (hW : W < 0) : HasDerivAt g0 (g1 W) W := by
    convert ((hdN W hW).const_add s).log (hp W hW) using 1
    dsimp only [g1]
    field_simp [hp W hW,hW.ne,show -W ≠ 0 by linarith]
  have h12 (W : ℝ) (hW : W < 0) : HasDerivAt g1 (g2 W) W := by
    have H := ((hdN W hW).const_mul (-N)).div
      (((hasDerivAt_id W).neg).mul ((hdN W hW).const_add s))
      (mul_ne_zero (by linarith : -W ≠ 0) (hp W hW))
    change HasDerivAt g1 _ W at H
    convert H using 1
    dsimp only [g2]
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,id_eq]
    field_simp [hp W hW,hW.ne,show -W ≠ 0 by linarith]
    ring
  have h23 : HasDerivAt g2
      (-N*(N-1)*(N-2)*(-V)^N/((-V)^3*(s+(-V)^N))+
      3*N^2*(N-1)*((-V)^N)^2/((-V)^3*(s+(-V)^N)^2)-
      2*N^3*((-V)^N)^3/((-V)^3*(s+(-V)^N)^3)) V := by
    have H1 := ((hdN V hV).const_mul (N*(N-1))).div
      ((((hasDerivAt_id V).neg).pow 2).mul ((hdN V hV).const_add s))
      (mul_ne_zero (pow_ne_zero 2 (by linarith : -V ≠ 0)) (hp V hV))
    have H2 := (((hdN V hV).pow 2).const_mul (N^2)).div
      ((((hasDerivAt_id V).neg).pow 2).mul (((hdN V hV).const_add s).pow 2))
      (mul_ne_zero (pow_ne_zero 2 (by linarith : -V ≠ 0)) (pow_ne_zero 2 (hp V hV)))
    have H := H1.sub H2
    change HasDerivAt g2 _ V at H
    convert H using 1
    simp only [Pi.pow_apply,Pi.mul_apply,Pi.neg_apply,id_eq]
    field_simp [hp V hV,hV.ne,show -V ≠ 0 by linarith]
    ring
  have h01e : EqOn (derivWithin g0 (Iio 0)) g1 (Iio 0) :=
    fun W hW => (h01 W hW).hasDerivWithinAt.derivWithin (uniqueDiffOn_Iio 0 W hW)
  have h12e : EqOn (derivWithin g1 (Iio 0)) g2 (Iio 0) :=
    fun W hW => (h12 W hW).hasDerivWithinAt.derivWithin (uniqueDiffOn_Iio 0 W hW)
  change iteratedDerivWithin 3 g0 (Iio 0) V = _
  simp only [iteratedDerivWithin_eq_iterate,Function.iterate_succ_apply,Function.iterate_zero_apply]
  have hderiv2 : EqOn (derivWithin (derivWithin g0 (Iio 0)) (Iio 0)) g2 (Iio 0) := by
    intro W hW
    rw [derivWithin_congr h01e (h01e hW)]
    exact h12e hW
  rw [derivWithin_congr hderiv2 (hderiv2 hV)]
  exact h23.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iio 0 V hV)

end CriticalCollapse.B0ChainARecovery.Prio3
