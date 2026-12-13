module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- IIF-PHI (II-F-CLOSE §4.4). The common-chart transport bracket
is bounded by the outgoing energy integrand and the three
logarithmic-error profiles. The two coincident profiles add. -/
theorem iifPhi_Q_force_profiles
    {U a eps W Y ell L B Ae Mv Cc Db P φu φv F : ℝ}
    (hU : 0 < U) (he : 0 ≤ eps) (he1 : eps ≤ 1)
    (hY : 0 ≤ Y) (hEll : 0 ≤ ell) (hB : 0 ≤ B)
    (hA : |Ae| ≤ L * U⁻¹)
    (hC : |Mv| ≤ B * eps * U⁻¹ * ell)
    (hD : |Cc| ≤ B * eps * U⁻¹ * (U ^ (a+2) + Y) * ell)
    (hφu : |φu| ≤ Db * U⁻¹)
    (hφv : |φv| ≤ Db * (W * U ^ (-1/2 : ℝ) + U ^ (a+1)))
    (hF : F = -Ae*P-(1-eps)*(Mv*φv+Cc*φu)) :
    |F| ≤ (L * U⁻¹) * |P| + (B*Db) * eps *
      (U ^ (-(3:ℝ)/2) * W + 2 * U ^ a + U ^ (-2:ℝ) * Y) * ell := by
  have hScale : |1-eps| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr he1)]; linarith only [he]
  have hterm := abs_add_le (Mv*φv) (Cc*φu)
  rw [abs_mul Mv, abs_mul Cc] at hterm
  have hsum := hterm.trans (add_le_add
    (mul_le_mul hC hφv (abs_nonneg _) (by positivity))
    (mul_le_mul hD hφu (abs_nonneg _) (by positivity)))
  calc
    _ ≤ |Ae| * |P| + |1-eps| * |Mv*φv+Cc*φu| := by
      rw [hF, sub_eq_add_neg]
      simpa only [abs_neg, abs_mul] using abs_add_le (-Ae*P) (-((1-eps)*(Mv*φv+Cc*φu)))
    _ ≤ (L * U⁻¹) * |P| + 1 *
        ((B*eps*U⁻¹*ell)*(Db*(W*U^(-1/2:ℝ)+U^(a+1))) +
          (B*eps*U⁻¹*(U^(a+2)+Y)*ell)*(Db*U⁻¹)) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
        (mul_le_mul hScale hsum (abs_nonneg _) zero_le_one)
    _ = _ := by
      have h₁ : U⁻¹ * U^(-1/2:ℝ) = U^(-(3:ℝ)/2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hU]
        norm_num
      have h₂ : U⁻¹ * U^(a+1) = U^a := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hU]
        congr 1; ring
      have h₃ : U⁻¹ * U⁻¹ = U^(-2:ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hU]
        norm_num
      have h₄ : U^(-2:ℝ) * U^(a+2) = U^a := by
        rw [← Real.rpow_add hU]
        congr 1; ring
      rw [show (B*eps*U⁻¹*ell)*(Db*(W*U^(-1/2:ℝ)+U^(a+1))) +
          (B*eps*U⁻¹*(U^(a+2)+Y)*ell)*(Db*U⁻¹) =
        (B*Db)*eps*((U⁻¹*U^(-1/2:ℝ))*W + U⁻¹*U^(a+1) +
          ((U⁻¹*U⁻¹)*U^(a+2)) + (U⁻¹*U⁻¹)*Y)*ell by ring, h₁,h₂,h₃,h₄]
      ring

/-- IIF-PHI (II-F-CLOSE §4.5). The radius-weighted P equation
splits into two Q-coupling profiles and four coefficient-error
profiles. The latter use the own-chart outgoing coefficient. -/
theorem iifPhi_P_force_profiles
    {s a q theta eps W Y A B M Be Ae Ab Bb Q φv φu F ρ : ℝ}
    (hs : 0 < s) (he : 0 ≤ eps) (he1 : eps ≤ 1)
    (hW : 0 ≤ W) (hY : 0 ≤ Y) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ M * s ^ (1/2 : ℝ))
    (hBe : |Be| ≤ A * (s ^ (a+1) + Y * s ^ (-1:ℝ)))
    (hAe : |Ae-Ab| ≤ A * eps * s ^ (a-theta))
    (hBdiff : |Be-Bb| ≤ A * eps * (s ^ (a+1-theta) + Y * s ^ (-1-theta)))
    (hQ : |Q| ≤ B * eps * s ^ q)
    (hφv : |φv| ≤ A * (W * s ^ (-1/2:ℝ) + s ^ (a+1)))
    (hφu : |φu| ≤ A * s ^ (-1:ℝ))
    (hF : F = ρ * (-Be*Q-(1-eps)*((Ae-Ab)*φv+(Be-Bb)*φu))) :
    |F| ≤ M * (A*B+A*A) * eps *
      ((s ^ (a+3/2+q) + Y*s ^ (q-1/2)) +
        (W*s ^ (a-theta) + s ^ (2*a+3/2-theta) +
          s ^ (a+1/2-theta) + Y*s ^ (-(3/2)-theta))) := by
  let fQ := s ^ (a+3/2+q) + Y*s ^ (q-1/2)
  let fG := W*s ^ (a-theta) + s ^ (2*a+3/2-theta) +
          s ^ (a+1/2-theta) + Y*s ^ (-(3/2)-theta)
  let G₁ := (A*eps*s^(a-theta)) * (A*(W*s^(-1/2:ℝ)+s^(a+1)))
  let G₂ := (A*eps*(s^(a+1-theta)+Y*s^(-1-theta))) * (A*s^(-1:ℝ))
  have hScale : |1-eps| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr he1)]; linarith only [he]
  have hG := abs_add_le ((Ae-Ab)*φv) ((Be-Bb)*φu)
  rw [abs_mul, abs_mul] at hG
  have hGs : |(Ae-Ab)*φv+(Be-Bb)*φu| ≤ G₁+G₂ :=
    hG.trans (add_le_add (mul_le_mul hAe hφv (abs_nonneg _) (by positivity))
      (mul_le_mul hBdiff hφu (abs_nonneg _) (by positivity)))
  have hQeq :
      s^(1/2:ℝ) * ((s^(a+1)+Y*s^(-1:ℝ))*s^q) = fQ := by
    rw [show s^(1/2:ℝ) * ((s^(a+1)+Y*s^(-1:ℝ))*s^q) =
      (s^(1/2:ℝ)*s^(a+1)*s^q)+Y*(s^(1/2:ℝ)*s^(-1:ℝ)*s^q) by ring]
    simp only [← Real.rpow_add hs, fQ]
    congr 3 <;> ring
  have hGeq : s^(1/2:ℝ) * (G₁+G₂) = (A*A*eps)*fG := by
    dsimp only [G₁,G₂]
    rw [show s^(1/2:ℝ) * ((A*eps*s^(a-theta)) * (A*(W*s^(-1/2:ℝ)+s^(a+1))) +
          (A*eps*(s^(a+1-theta)+Y*s^(-1-theta))) * (A*s^(-1:ℝ))) =
      (A*A*eps)*(W*(s^(1/2:ℝ)*s^(a-theta)*s^(-1/2:ℝ)) +
        (s^(1/2:ℝ)*s^(a-theta)*s^(a+1)) +
        (s^(1/2:ℝ)*s^(a+1-theta)*s^(-1:ℝ)) +
        Y*(s^(1/2:ℝ)*s^(-1-theta)*s^(-1:ℝ))) by ring]
    simp only [← Real.rpow_add hs, fG]
    rw [show (1/2:ℝ)+(a-theta)+(-1/2)=a-theta by ring,
      show (1/2:ℝ)+(a-theta)+(a+1)=2*a+3/2-theta by ring,
      show (1/2:ℝ)+(a+1-theta)+(-1)=a+1/2-theta by ring,
      show (1/2:ℝ)+(-1-theta)+(-1)= -(3/2)-theta by ring]
  have hTri : |-Be*Q-(1-eps)*((Ae-Ab)*φv+(Be-Bb)*φu)| ≤
      |Be| * |Q| + |1-eps| * |(Ae-Ab)*φv+(Be-Bb)*φu| := by
    rw [sub_eq_add_neg]
    simpa only [abs_neg, abs_mul] using abs_add_le (-Be*Q) (-((1-eps)*((Ae-Ab)*φv+(Be-Bb)*φu)))
  calc
    _ ≤ (M*s^(1/2:ℝ)) *
        ((A*(s^(a+1)+Y*s^(-1:ℝ)))*(B*eps*s^q) + (G₁+G₂)) := by
      rw [hF,abs_mul,abs_of_nonneg hρ]
      exact mul_le_mul hρ' (hTri.trans (add_le_add
        (mul_le_mul hBe hQ (abs_nonneg _) (by positivity))
        (by simpa only [one_mul] using (mul_le_mul hScale hGs (abs_nonneg _) zero_le_one))))
        (abs_nonneg _) (by positivity)
    _ = M * ((A*B*eps)*fQ + (A*A*eps)*fG) := by
      rw [← hQeq,← hGeq]
      ring
    _ ≤ _ := by
      change _ ≤ M*(A*B+A*A)*eps*(fQ+fG)
      have h₁ : 0 ≤ M*(A*B*eps)*fG := by dsimp [fG]; positivity
      have h₂ : 0 ≤ M*(A*A*eps)*fQ := by dsimp [fQ]; positivity
      nlinarith only [h₁,h₂]

end CriticalCollapse.MiscBGB
