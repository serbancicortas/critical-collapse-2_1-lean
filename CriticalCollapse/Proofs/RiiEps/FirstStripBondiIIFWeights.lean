module

public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- For RIIE1-BD (RIIE1-CLOSE §6.2), the refined IIF rows give the
weights needed by paired Bondi telescoping. The angular loss stays on the
angular term, and the factors in theta are absorbed before the cone and
epsilon are chosen. This applies to the local numerical rows. -/
theorem first_strip_iif_to_bondi_weights (n : ℕ) (hn : 4 ≤ n)
    (eta B : ℝ) (heta : 0 < eta) (hB : 0 ≤ B) :
    let a := 1-1/(2*(n : ℝ))
    let alpha := a*(a+1)
    let theta := eta/(40*(n : ℝ))
    ∃ C ≥ (1 : ℝ), ∀ U W eps dR duR Q P ell : ℝ, 0 < U → U ≤ 1 → 0 < W → 0 ≤ eps →
      |dR| ≤ B*theta⁻¹*eps*U^(a+2-theta) →
      |duR| ≤ B*theta⁻¹*eps*U^(2-theta) →
      |Q| ≤ B*theta⁻¹^2*eps*U^((a-1)/2-2*theta) →
      |P| ≤ B*theta⁻¹^2*eps*(U^(a+1-2*theta)+ell*W^((n : ℝ)-1)*U^(-(1/2 : ℝ))) →
      ell ≤ B*eta⁻¹*W^(-eta) →
      |dR| ≤ C*eps*U^(a+2-eta) ∧
      |-2*duR| ≤ C*eps*U^(2-eta) ∧
      |Q| ≤ C*eps*U^(1-alpha-eta) ∧
      |P| ≤ C*eps*U^(-eta)*(U^(a+1)+W^((n : ℝ)-1-eta)*U^(-(1/2 : ℝ))) := by
  intro a alpha theta
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (7/8 : ℝ) ≤ a := by
    have h := (Elem.b0Par_c_sq_mem n hn).1.1
    rw [Elem.b0Par_c_sq n hn] at h
    exact h
  have ht : 0 < theta := by dsimp [theta]; positivity
  have htt : 2*theta ≤ eta := by
    dsimp [theta]
    have hden : 0 < 40*(n : ℝ) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith only [mul_nonneg heta.le (show 0 ≤ 40*(n : ℝ)-2 by linarith)]
  have hq : 1-alpha-eta ≤ (a-1)/2-2*theta := by
    dsimp only [alpha]
    nlinarith only [htt,ha,mul_nonneg (show 0 ≤ a-7/8 by linarith) (show 0 ≤ a+7/8 by linarith)]
  let C := 1+2*B*theta⁻¹+B*theta⁻¹^2*(1+B*eta⁻¹)
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ 2*B*theta⁻¹ by positivity,
      show 0 ≤ B*theta⁻¹^2*(1+B*eta⁻¹) by positivity]
  have hCR : B*theta⁻¹ ≤ C := by
    have h : 0 ≤ B*theta⁻¹ := by positivity
    have h' : 0 ≤ B*theta⁻¹^2*(1+B*eta⁻¹) := by positivity
    dsimp only [C]
    linarith
  have hCR2 : 2*B*theta⁻¹ ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ B*theta⁻¹^2*(1+B*eta⁻¹) by positivity]
  have hCQ : B*theta⁻¹^2 ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ 2*B*theta⁻¹ by positivity,
      show 0 ≤ B*theta⁻¹^2*(B*eta⁻¹) by positivity,
      show B*theta⁻¹^2*(1+B*eta⁻¹) =
        B*theta⁻¹^2+B*theta⁻¹^2*(B*eta⁻¹) by ring]
  have hCP : B*theta⁻¹^2*(B*eta⁻¹) ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ 2*B*theta⁻¹ by positivity,
      show 0 ≤ B*theta⁻¹^2 by positivity,
      show B*theta⁻¹^2*(1+B*eta⁻¹) =
        B*theta⁻¹^2+B*theta⁻¹^2*(B*eta⁻¹) by ring]
  refine ⟨C,hC1,?_⟩
  intro U W eps dR duR Q P ell hU hU1 hW he hR hRu hQ hP hell
  have scale {x k j m : ℝ} (hx : x ≤ k*eps*U^j) (hk : k ≤ C) (hm : m ≤ j) :
      x ≤ C*eps*U^m :=
    hx.trans (mul_le_mul (mul_le_mul_of_nonneg_right hk he)
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 hm) (by positivity) (by positivity))
  have hRu' : |-2*duR| ≤ (2*B*theta⁻¹)*eps*U^(2-theta) := by
    rw [abs_mul,show |(-2 : ℝ)| = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left hRu (by norm_num)).trans_eq (by ring)
  refine ⟨scale hR hCR (by linarith),scale hRu' hCR2 (by linarith),
    scale hQ hCQ hq,?_⟩
  have hbase : 1 ≤ U^(-eta) := by
    rw [← Real.rpow_zero U]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  have hfirst := scale (le_refl (B*theta⁻¹^2*eps*U^(a+1-2*theta))) hCQ
    (show a+1-eta ≤ a+1-2*theta by linarith)
  have hsecond : B*theta⁻¹^2*eps*(ell*W^((n : ℝ)-1)*U^(-(1/2 : ℝ))) ≤
      C*eps*(U^(-eta)*(W^((n : ℝ)-1-eta)*U^(-(1/2 : ℝ)))) := by
    calc
      _ ≤ B*theta⁻¹^2*eps*((B*eta⁻¹*W^(-eta))*W^((n : ℝ)-1)*U^(-(1/2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hell (by positivity)) (by positivity)) (by positivity)
      _ = B*theta⁻¹^2*(B*eta⁻¹)*eps*(W^((n : ℝ)-1-eta)*U^(-(1/2 : ℝ))) := by
        rw [sub_eq_add_neg (a := (n : ℝ)-1), Real.rpow_add hW]
        ring
      _ ≤ _ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hCP he)
          (le_mul_of_one_le_left (by positivity) hbase) (by positivity) (by positivity)
  have hfirst' : B*theta⁻¹^2*eps*U^(a+1-2*theta) ≤ C*eps*(U^(-eta)*U^(a+1)) := by
    rw [← Real.rpow_add hU,show -eta+(a+1) = a+1-eta by ring]
    exact hfirst
  refine hP.trans ?_
  simpa only [mul_add,mul_assoc] using add_le_add hfirst' hsecond

end CriticalCollapse.RiiEps
