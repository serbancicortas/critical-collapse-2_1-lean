module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedFieldCalculus

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set RiiOwnerC

/-- Scalar algebra for the second lapse jet in arXiv v1 L.1852. -/
theorem combinedThird_lapseJet_bound {B O L M W A E : ℝ}
    (hB : 1 ≤ B) (hW : 0 ≤ W) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hO : |O| ≤ B*W) (hL : |L| ≤ B*A) (hM : |M| ≤ B*E) :
    |O*(M+L^2)| ≤ B^3*(W*(E+A^2)) := by
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hs : L^2 ≤ (B*A)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg L) hL 2
  have hM' : |M+L^2| ≤ B*E+(B*A)^2 :=
    (abs_add_le _ _).trans (by rw [abs_sq]; exact add_le_add hM hs)
  rw [abs_mul]
  calc
    _ ≤ (B*W)*(B*E+(B*A)^2) := mul_le_mul hO hM' (abs_nonneg _) (by positivity)
    _ = B^2*W*E+B^3*W*A^2 := by ring
    _ ≤ B^3*W*E+B^3*W*A^2 := by
      gcongr
      nlinarith only [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hB)]
    _ = _ := by ring

/-- Unweighting the second scalar jet at arXiv v1 L.1802. -/
theorem combinedThird_unweight_second {X r κ q N Y C f : ℝ}
    (hX : 0 < X) (hκ : 0 < κ) (hr : κ*X ≤ r)
    (hf : |Real.sqrt r*f| ≤ C*(Y^(N-2)+X^(2*q+5/2))) :
    |f| ≤ (C*κ^(-1/2:ℝ))*(X^(2*q+2)+Y^(N-2)*X^(-1/2:ℝ)) := by
  have hh := unweight_sqrt_bound hX hκ hr hf
  have he : X^(-1/2:ℝ)*X^(2*q+5/2)=X^(2*q+2) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  apply hh.trans_eq
  calc
    _ = (C*κ^(-1/2:ℝ))*(X^(-1/2:ℝ)*Y^(N-2)+X^(-1/2:ℝ)*X^(2*q+5/2)) := by ring
    _ = _ := by rw [he]; ring

/-- Unweighting the third scalar jet at arXiv v1 L.1847. -/
theorem combinedThird_unweight_third {X r κ q N Y m C f : ℝ}
    (hX : 0 < X) (hκ : 0 < κ) (hr : κ*X ≤ r)
    (hf : |Real.sqrt r*f| ≤ C*(X^(3*q+7/2)+Y^(N-3)+Y^(N-2)*m^(-1/2:ℝ)*X^(q+3/2))) :
    |f| ≤ (C*κ^(-1/2:ℝ))*(X^(3*q+3)+Y^(N-3)*X^(-1/2:ℝ)+Y^(N-2)*m^(-1/2:ℝ)*X^(q+1)) := by
  have hh := unweight_sqrt_bound hX hκ hr hf
  have he1 : X^(-1/2:ℝ)*X^(3*q+7/2)=X^(3*q+3) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  have he2 : X^(-1/2:ℝ)*X^(q+3/2)=X^(q+1) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  apply hh.trans_eq
  calc
    _ = (C*κ^(-1/2:ℝ))*(X^(-1/2:ℝ)*X^(3*q+7/2)+
      Y^(N-3)*X^(-1/2:ℝ)+Y^(N-2)*m^(-1/2:ℝ)*(X^(-1/2:ℝ)*X^(q+3/2))) := by ring
    _ = _ := by rw [he1,he2]

end CriticalCollapse.B0ChainARecovery.Prio3
