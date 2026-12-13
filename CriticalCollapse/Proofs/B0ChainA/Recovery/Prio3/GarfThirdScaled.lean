module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.GarfThirdFormula

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set GarfEight

/-- Literal fixed-u third Garfinkle jet at arXiv v1 L.1864. Its ratio to the
printed comparison weight is an explicit rational function of |V|^n/sqrt|u|. -/
theorem garfThird_scaled (n : ℕ) (c : ℝ) {u V : ℝ} (hu : u < 0) (hV : V < 0) :
    let t := |V|^n/Real.sqrt |u|
    2*c*iteratedDerivWithin 3 (chartPhi c n u) (Iio 0) V =
      (|V|^((n:ℝ)-3)*|u|^(-1/2:ℝ))*
        (4*c^2*(n:ℝ)*(((n:ℝ)-1)*((n:ℝ)-2)+(-(n:ℝ)^2-3*n+4)*t+2*t^2)/(1+t)^3) := by
  intro t
  let s := Real.sqrt |u|
  have hs : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr hu.ne)
  have hsp : 0 < Real.sqrt |u| := hs
  have hvp : 0 < -V := neg_pos.mpr hV
  have hy : 0 < |V| := abs_pos.mpr hV.ne
  have hphi : EqOn (chartPhi c n u)
      (fun W => 2*c*Real.log 2+(-2*c)*Real.log (s+(-W)^(n:ℝ))) (Iio 0) := by
    intro W hW
    have hpow : Real.sqrt (-chartV n W)=(-W)^n := by
      unfold chartV
      rw [neg_neg,show 2*(n:ℝ)=((2*n:ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast,
        show 2*n=n*2 by omega,pow_mul,Real.sqrt_sq_eq_abs,
        abs_of_pos (pow_pos (neg_pos.mpr hW) n)]
    change -2*c*Real.log ((Real.sqrt (-u)+Real.sqrt (-chartV n W))/2)=_
    rw [hpow,← abs_of_neg hu,← Real.rpow_natCast]
    rw [Real.log_div (by have hWp : 0 < -W := neg_pos.mpr hW; positivity : Real.sqrt |u|+(-W)^(n:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    dsimp [s]
    ring
  rw [iteratedDerivWithin_congr hphi hV,iteratedDerivWithin_const_add (by norm_num : 0 < (3:ℕ)),
    iteratedDerivWithin_const_mul_field,log_power_third hs hV]
  have hi : |u|^(-1/2:ℝ) = s⁻¹ := by
    rw [show (-1/2:ℝ)= -(1/2:ℝ) by norm_num,Real.rpow_neg (abs_nonneg u),← Real.sqrt_eq_rpow]
  rw [hi,Real.rpow_sub hy,Real.rpow_natCast,abs_of_neg hV]
  dsimp only [t,s] at *
  rw [abs_of_neg hV]
  have hsn : s+(-V)^(n:ℝ) ≠ 0 := by positivity
  have hty : 1+(-V)^n/s ≠ 0 := by positivity
  simp only [Real.rpow_natCast,Real.rpow_ofNat] at hsn ⊢
  field_simp [hs.ne',hsp.ne',hV.ne,hsn,hty]
  ring

end CriticalCollapse.B0ChainARecovery.Prio3
