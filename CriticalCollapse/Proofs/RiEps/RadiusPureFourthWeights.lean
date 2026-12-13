module

public import CriticalCollapse.Proofs.RiEps.RadiusPureFourth

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U9): all products
of twice-differentiated Ray-u fit the stated fourth-radius scale.
W is the square-root X scale and bounds the logarithmic factors. -/
theorem radiusFourthU_algebra
    {B U W r ru ruu ruuu pu puu puuu Lu Luu Luuu : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 1 ≤ W)
    (hr0 : 0 ≤ r) (hrU : r ≤ U)
    (hru : |ru| ≤ B) (hruu : |ruu| ≤ B*U) (hruuu : |ruuu| ≤ B*W^2)
    (hpu : |pu| ≤ B/U) (hpuu : |puu| ≤ B/U^2*W) (hpuuu : |puuu| ≤ B/U^3*W^3)
    (hLu : |Lu| ≤ B/U) (hLuu : |Luu| ≤ B/U^2*W^2) (hLuuu : |Luuu| ≤ B/U^3*W^2) :
    |ruuu*Lu+2*ruu*Luu+ru*Luuu-ruu*pu^2-4*ru*pu*puu-
      2*r*(puu^2+pu*puuu)| ≤ (8*B^2+5*B^3)/U^3*W^3 := by
  have hW0 : 0 ≤ W := le_trans (by norm_num) hW
  have hW2 : W ≤ W^2 := by nlinarith only [mul_nonneg hW0 (sub_nonneg.mpr hW)]
  have hW3 : W^2 ≤ W^3 := by nlinarith only [mul_nonneg (sq_nonneg W) (sub_nonneg.mpr hW)]
  have hW13 : 1 ≤ W^3 := hW.trans (hW2.trans hW3)
  have hU2 : U^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 1+U)]
  have hscale : 1/U ≤ 1/U^3 := by
    apply (div_le_div_iff₀ hU (pow_pos hU 3)).2
    nlinarith only [mul_le_mul_of_nonneg_left hU2 hU.le]
  have hh1 : B^2*W^2*(1/U) ≤ B^2*W^3*(1/U^3) := by gcongr
  have hh3 : B^2/U^3*W^2 ≤ B^2/U^3*W^3 := by gcongr
  have hh4 : B^3*(1/U) ≤ B^3*(1/U^3)*W^3 :=
    (mul_le_mul_of_nonneg_left hscale (pow_nonneg hB 3)).trans
      (le_mul_of_one_le_right (by positivity) hW13)
  have hh5 : 4*B^3/U^3*W ≤ 4*B^3/U^3*W^3 := by gcongr; exact hW2.trans hW3
  calc
    _ ≤ |ruuu| *|Lu|+2*|ruu| *|Luu|+|ru| *|Luuu|+|ruu| *|pu|^2+
        4*|ru| *|pu| *|puu|+2*r*(|puu|^2+|pu| *|puuu|) := by
      have h1 := abs_add_le (ruuu*Lu) (2*ruu*Luu)
      have h2 := abs_add_le (ruuu*Lu+2*ruu*Luu) (ru*Luuu)
      have h3 := abs_sub (ruuu*Lu+2*ruu*Luu+ru*Luuu) (ruu*pu^2)
      have h4 := abs_sub (ruuu*Lu+2*ruu*Luu+ru*Luuu-ruu*pu^2) (4*ru*pu*puu)
      have h5 := abs_sub (ruuu*Lu+2*ruu*Luu+ru*Luuu-ruu*pu^2-4*ru*pu*puu) (2*r*(puu^2+pu*puuu))
      have h6 := abs_add_le (puu^2) (pu*puuu)
      simp only [abs_mul,abs_pow,abs_of_nonneg hr0,
        show |(2:ℝ)| = 2 by norm_num,show |(4:ℝ)| = 4 by norm_num] at h1 h2 h3 h4 h5 h6
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2*r by positivity)
      linarith only [h1,h2,h3,h4,h5,h7]
    _ ≤ (B*W^2)*(B/U)+2*(B*U)*(B/U^2*W^2)+B*(B/U^3*W^2)+
        (B*U)*(B/U)^2+4*B*(B/U)*(B/U^2*W)+
        2*U*((B/U^2*W)^2+(B/U)*(B/U^3*W^3)) := by gcongr
    _ = B^2*W^2*(1/U)+2*B^2*W^2*(1/U)+B^2/U^3*W^2+
        B^3*(1/U)+4*B^3/U^3*W+2*B^2/U^3*W^2+2*B^2/U^3*W^3 := by field_simp; ring
    _ ≤ B^2*W^3*(1/U^3)+2*B^2*W^3*(1/U^3)+B^2/U^3*W^3+
        B^3*(1/U^3)*W^3+4*B^3/U^3*W^3+2*B^2/U^3*W^3+2*B^2/U^3*W^3 := by
      simp only [div_eq_mul_inv,one_mul] at hh1 hh3 hh4 hh5 ⊢
      nlinarith only [hh1,hh3,hh4,hh5]
    _ = _ := by ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U9): the actual
C3 solution has the U^-3 X^(3/2) fourth-radius bound from lower-order
radius, scalar and log-lapse rows. Its positive coefficient depends
only on B and is chosen before the solution, point and scales. -/
theorem radiusFourthU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → ∀ {p : ℝ × ℝ}, p ∈ D →
      ∀ {U X : ℝ}, 0 < U → U ≤ 1 → 1 ≤ X →
      let L := fun q => Real.log (O q)
      0 ≤ r p → r p ≤ U →
      |partialU D r p| ≤ B → |partialU D (partialU D r) p| ≤ B*U →
      |partialU D (partialU D (partialU D r)) p| ≤ B*X →
      |partialU D phi p| ≤ B/U →
      |partialU D (partialU D phi) p| ≤ B/U^2*X^(1/2 : ℝ) →
      |partialU D (partialU D (partialU D phi)) p| ≤ B/U^3*X^(3/2 : ℝ) →
      |partialU D L p| ≤ B/U →
      |partialU D (partialU D L) p| ≤ B/U^2*X →
      |partialU D (partialU D (partialU D L)) p| ≤ B/U^3*X →
      |partialU D (partialU D (partialU D (partialU D r))) p| ≤ C/U^3*X^(3/2 : ℝ) := by
  let K := 8*B^2+5*B^3
  let C := 1+K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O r phi Lambda hs p hp U X hU hU1 hX L hr0 hrU hru hruu hruuu hpu hpuu hpuuu hLu hLuu hLuuu
  have hW : 1 ≤ X^(1/2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hX0 : 0 ≤ X := le_trans (by norm_num) hX
  have hW2 : (X^(1/2 : ℝ))^2 = X := by rw [← Real.rpow_mul_natCast hX0]; norm_num
  have hW3 : (X^(1/2 : ℝ))^3 = X^(3/2 : ℝ) := by rw [← Real.rpow_mul_natCast hX0]; norm_num
  rw [radiusFourthU_of_solution hs hp]
  have H := radiusFourthU_algebra hB hU hU1 hW hr0 hrU hru hruu
    (by simpa only [hW2] using hruuu) hpu hpuu
    (by simpa only [hW3] using hpuuu) hLu
    (by simpa only [hW2] using hLuu) (by simpa only [hW2] using hLuuu)
  calc
    _ ≤ K/U^3*X^(3/2 : ℝ) := by simpa only [hW3,K] using H
    _ ≤ C/U^3*X^(3/2 : ℝ) := by gcongr; dsimp only [C]; linarith only []

end CriticalCollapse.RiEps
