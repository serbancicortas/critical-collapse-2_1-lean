module

public import CriticalCollapse.Proofs.P66ExtB.Taylor

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-TRANS (P66-CLOSE §3.3, Step 3): the transformed
Raychaudhuri equation, with the scalar scaling (1-epsilon) and the
s=epsilon(2-epsilon) inverse-Jacobian correction. -/
theorem transformedRayV (ε J r r₁ r₂ ω₁ φ₁ g₁ : ℝ)
    (hRay : r₂ = ω₁*r₁-r*φ₁^2) (hGamma : g₁*r₁ = r*φ₁^2) :
    J^2*r₂ + ε*(2-ε)*J^2*g₁*r₁ =
      (J*ω₁)*(J*r₁)-r*((1-ε)*J*φ₁)^2 := by
  rw [hRay]
  calc
    _ = J^2*(ω₁*r₁-r*φ₁^2) + ε*(2-ε)*J^2*(g₁*r₁) := by ring
    _ = _ := by rw [hGamma]; ring

/-- Graph node P66-TRANS (P66-CLOSE §3.3, Step 1): the order-three
Faà di Bruno polynomial has the exact Bell coefficient 5 in the weighted
norm. Set t=|u_epsilon|^beta and F=C_E (or F=C_E|u_epsilon| for radius). -/
theorem compositionThird_bound {K F t f₁ f₂ f₃ J₁ J₂ J₃ : ℝ}
    (hK : 1 ≤ K) (hF : 0 ≤ F) (ht : 0 ≤ t)
    (hf₁ : |f₁| ≤ F*t) (hf₂ : |f₂| ≤ F*t^2) (hf₃ : |f₃| ≤ F*t^3)
    (hJ₁ : |J₁| ≤ K) (hJ₂ : |J₂| ≤ K*t) (hJ₃ : |J₃| ≤ K*t^2) :
    |f₃*J₁^3 + 3*f₂*J₁*J₂ + f₁*J₃| ≤ 5*K^3*F*t^3 := by
  have hK0 : 0 ≤ K := by linarith
  have hK2 : K^2 ≤ K^3 := by nlinarith [sq_nonneg K]
  have hK3 : K ≤ K^3 := by nlinarith [sq_nonneg (K-1)]
  have hsum := abs_add_le (f₃*J₁^3 + 3*f₂*J₁*J₂) (f₁*J₃)
  have hpair := abs_add_le (f₃*J₁^3) (3*f₂*J₁*J₂)
  have b₃ : |f₃*J₁^3| ≤ K^3*F*t^3 := by
    rw [abs_mul, abs_pow]
    calc
      _ ≤ (F*t^3)*K^3 := by gcongr
      _ = _ := by ring
  have b₂ : |3*f₂*J₁*J₂| ≤ 3*K^3*F*t^3 := by
    simp only [abs_mul]
    norm_num only [abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
    calc
      _ ≤ 3*(F*t^2)*K*(K*t) := by gcongr
      _ = 3*K^2*F*t^3 := by ring
      _ ≤ _ := by gcongr
  have b₁ : |f₁*J₃| ≤ K^3*F*t^3 := by
    rw [abs_mul]
    calc
      _ ≤ (F*t)*(K*t^2) := by gcongr
      _ = K*F*t^3 := by ring
      _ ≤ _ := by gcongr
  nlinarith

/-- Graph node P66-TRANS (P66-CLOSE §3.3, Step 2; T-reg): the prescribed
outgoing scalar/log-lapse/radius have the source C3/C3/C4 regularity on
the positive outgoing interval, by composition with the C4 inverse chart.
This lemma does not use the Region-II epsilon solution or its corner jets. -/
theorem coneData_contDiff {S T : Set ℝ} {ε shift : ℝ}
    {V φ ω r : ℝ → ℝ}
    (hV : ContDiffOn ℝ 4 V S) (hVT : MapsTo V S T)
    (hφ : ContDiffOn ℝ 3 φ T) (hω : ContDiffOn ℝ 3 ω T)
    (hr : ContDiffOn ℝ 4 r T) :
    ContDiffOn ℝ 3 (fun w => (1-ε)*φ (V w)) S ∧
    ContDiffOn ℝ 3 (fun w => shift+ω (V w)) S ∧
    ContDiffOn ℝ 4 (fun w => r (V w)) S := by
  have hV3 : ContDiffOn ℝ 3 V S := hV.of_le (by norm_num)
  exact ⟨contDiffOn_const.mul (hφ.comp hV3 hVT),
    contDiffOn_const.add (hω.comp hV3 hVT), hr.comp hV hVT⟩

end CriticalCollapse.P66ExtB
