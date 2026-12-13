module

public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace CriticalCollapse.NonColl

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, physical-chart domination).
A bound for the first source and the two commuted sources in the
corrected chart controls the physical second and third source
polynomials when the Jacobian and its two derivatives are bounded. -/
theorem seamC3S1_physicalSourceMajorant
    {j j₁ j₂ f₁ f₂ f₃ C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hj : |j| ≤ C) (hj₁ : |j₁| ≤ C) (hj₂ : |j₂| ≤ C)
    (hf₁ : |f₁| ≤ K) (hf₂ : |f₂| ≤ K) (hf₃ : |f₃| ≤ K) :
    |j^2*f₂+j₁*f₁| ≤ (C^2+C)*K ∧
    |j^3*f₃+3*j*j₁*f₂+j₂*f₁| ≤ (C^3+3*C^2+C)*K := by
  constructor
  · calc
      |j^2*f₂+j₁*f₁| ≤ |j^2*f₂|+|j₁*f₁| := abs_add_le _ _
      _ = |j|^2*|f₂|+|j₁| *|f₁| := by simp only [abs_mul,abs_pow]
      _ ≤ C^2*K+C*K := by gcongr
      _ = (C^2+C)*K := by ring
  · calc
      |j^3*f₃+3*j*j₁*f₂+j₂*f₁| ≤ |j^3*f₃|+|3*j*j₁*f₂|+|j₂*f₁| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |j|^3*|f₃|+3*|j| *|j₁| *|f₂|+|j₂| *|f₁| := by simp [abs_mul,abs_pow]
      _ ≤ C^3*K+3*C*C*K+C*K := by gcongr
      _ = (C^3+3*C^2+C)*K := by ring

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
The first-order wave sources are bounded on the same positive-radius
band by the first-jet bounds alone. -/
theorem seamC3S1_firstForcingBound {R r p q ψ O M Λ : ℝ}
    (hR : 0 < R) (hr : R ≤ r) (hM : 0 ≤ M)
    (hp : |p| ≤ M) (hq : |q| ≤ M) (hψ : |ψ| ≤ M) (hO : |O| ≤ M) :
    let K := max (M^2/(2*Real.sqrt R)) (M^2+|Λ/2| *M)
    0 ≤ K ∧ |-(p*ψ)/(2*Real.sqrt r)| ≤ K ∧ |-(ψ*q)+Λ/2*O| ≤ K := by
  intro K
  have h₁ : 0 < 2*Real.sqrt R := mul_pos two_pos (Real.sqrt_pos.mpr hR)
  have h₂ : 0 < 2*Real.sqrt r := mul_pos two_pos (Real.sqrt_pos.mpr (hR.trans_le hr))
  have hSize (x y : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) : |x*y| ≤ M^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul hx hy (abs_nonneg _) hM
  refine ⟨(div_nonneg (sq_nonneg _) h₁.le).trans (le_max_left _ _),?_,?_⟩
  · rw [abs_div,abs_neg,abs_of_pos h₂]
    calc
      |p*ψ| /(2*Real.sqrt r) ≤ M^2/(2*Real.sqrt r) :=
        div_le_div_of_nonneg_right (hSize p ψ hp hψ) h₂.le
      _ ≤ M^2/(2*Real.sqrt R) :=
        div_le_div_of_nonneg_left (sq_nonneg _) h₁
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) two_pos.le)
      _ ≤ K := le_max_left _ _
  · calc
      |-(ψ*q)+Λ/2*O| ≤ |-(ψ*q)|+|Λ/2*O| := abs_add_le _ _
      _ ≤ M^2+|Λ/2| *M := by
        rw [abs_neg,abs_mul (Λ/2)]
        exact add_le_add (hSize ψ q hψ hq) (mul_le_mul_of_nonneg_left hO (abs_nonneg _))
      _ ≤ K := le_max_right _ _

end CriticalCollapse.NonColl
