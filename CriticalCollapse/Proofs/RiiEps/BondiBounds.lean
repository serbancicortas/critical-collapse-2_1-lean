module

public import CriticalCollapse.Proofs.RiiEps.BondiMajorants
public import CriticalCollapse.Proofs.RiiEps.BondiJets
public import CriticalCollapse.Proofs.RiiEps.ScalarClosed

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE2-M (source L.2723–2728), conditional
analytic export: all six printed Bondi families from the consumed G/REG and
Z0 clauses and the first-order Bondi equations. The chart domains are explicit;
the single constant is chosen before the cone, epsilon, and point. G and Z0
are explicit hypotheses. -/
theorem riiE2M_of_inputs {C L : ℝ} (hC : 1 ≤ C) :
    ∃ K > 0, ∀ (n U t : ℝ) (I J : Set ℝ) (f g b N r : ℝ → ℝ) (v : ℝ),
      4 ≤ n → 0 < U → U ≤ 1 → 0 ≤ t → t ≤ 1 →
      UniqueDiffOn ℝ I → UniqueDiffOn ℝ J → v ∈ I → MapsTo r I J →
      (∀ x ∈ J, x ≠ 0) →
      (ContDiffOn ℝ 3 f J ∧ ContDiffOn ℝ 3 r I ∧
        (U^(3-1/(2*n))+t^(2*n-1))/C ≤ derivWithin r I v ∧
        |derivWithin (f ∘ r) I v| ≤ C*stripScalarWeight n U t 1 ∧
        |iteratedDerivWithin 2 (f ∘ r) I v| ≤ C*stripScalarWeight n U t 2 ∧
        |iteratedDerivWithin 3 (f ∘ r) I v| ≤ C*stripScalarWeight n U t 3 ∧
        |iteratedDerivWithin 2 r I v| ≤ C*stripRadiusWeight n U t 2 ∧
        |iteratedDerivWithin 3 r I v| ≤ C*stripRadiusWeight n U t 3) →
      (U/C ≤ r v ∧ |r v| ≤ C*U ∧ |g (r v)| ≤ C*U^(-(2 : ℝ)) ∧
        |b (r v)| ≤ C ∧ |N (r v)| ≤ C*U^(-(1 : ℝ))) →
      (∀ x ∈ J, HasDerivWithinAt g (g x*x*(derivWithin f J x)^2) J x) →
      (∀ x ∈ J, HasDerivWithinAt b (-L*g x*x) J x) →
      (∀ x ∈ J, HasDerivWithinAt N
        (b x*derivWithin f J x/(4*x)-N x/(2*x)) J x) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j g J (r v)| ≤
          K*(U^(-2-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j b J (r v)| ≤
          K*(U^(-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ)))) ∧
      |b (r v)| ≤ K ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j f J (r v)| ≤
          K*(U^(-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |iteratedDerivWithin j N J (r v)| ≤
          K*(U^(-1-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ)))) ∧
      |N (r v)| ≤ K*U^(-(1 : ℝ)) := by
  let D := 74*C^8+C+|L|+1
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [abs_nonneg L,show 0 ≤ C^8 by positivity]
  have hDC : C ≤ D := by dsimp [D]; nlinarith [abs_nonneg L,show 0 ≤ 74*C^8 by positivity]
  have hDS : 74*C^8 ≤ D := by dsimp [D]; linarith [abs_nonneg L]
  have hDL : |L| ≤ D := by dsimp [D]; nlinarith [show 0 ≤ C^8 by positivity]
  obtain ⟨K,hK,hbound⟩ := bondi_polynomial_majorants hD
  refine ⟨K+D,by positivity,?_⟩
  intro n U t I J f g b N r v hn hU hU1 ht ht1 hI hJ hv hmap hx0
    hSTRIP2G hSTRIP2Z0 hg hb hN
  obtain ⟨hf,hr,hr1,hf1,hf2,hf3,hr2,hr3⟩ := hSTRIP2G
  obtain ⟨hr0,hradius,hgamma,hbar,hnull⟩ := hSTRIP2Z0
  have hscalar := scalar_closed_bounds_of_rows hn hU hU1 ht ht1 hC hI hJ hv hmap
    hf hr hr1 hf1 hf2 hf3 hr2 hr3
  have hC0 : 0 < C := by linarith
  have hrpos : 0 < r v := (div_pos hU hC0).trans_le hr0
  have hrecip : |(r v)⁻¹| ≤ C*U^(-(1 : ℝ)) := by
    rw [abs_inv,abs_of_pos hrpos,Real.rpow_neg_one]
    calc
      (r v)⁻¹ ≤ (U/C)⁻¹ := (inv_le_inv₀ hrpos (div_pos hU hC0)).mpr hr0
      _ = C*U⁻¹ := by rw [inv_div]; ring
  have hscalarD (j : ℕ) (hj : 1 ≤ j) (hj3 : j ≤ 3) :
      |iteratedDerivWithin j f J (r v)| ≤
        D*(U^(-(j : ℝ))+t^((1 : ℝ)/2)*U^(-3*(j : ℝ))) :=
    (hscalar j hj hj3).trans (mul_le_mul_of_nonneg_right hDS (by positivity))
  have hp : |derivWithin f J (r v)| ≤ D*(U^(-(1 : ℝ))+t^((1 : ℝ)/2)*U^(-(3 : ℝ))) := by
    simpa only [iteratedDerivWithin_one,Nat.cast_one,mul_one] using hscalarD 1 (by omega) (by omega)
  have hq : |iteratedDerivWithin 2 f J (r v)| ≤ D*(U^(-(2 : ℝ))+t^((1 : ℝ)/2)*U^(-(6 : ℝ))) := by
    convert hscalarD 2 (by omega) (by omega) using 1 <;> norm_num
  have hz : |iteratedDerivWithin 3 f J (r v)| ≤ D*(U^(-(3 : ℝ))+t^((1 : ℝ)/2)*U^(-(9 : ℝ))) := by
    convert hscalarD 3 (by omega) (by omega) using 1 <;> norm_num
  have hd1 : t^((1 : ℝ)/2) ≤ 1 := by
    simpa using Real.rpow_le_rpow ht ht1 (by norm_num : (0 : ℝ) ≤ 1/2)
  obtain ⟨hg1,hg2,hg3,hb1,hb2,hb3,hN1,hN2,hN3⟩ := hbound U (t^((1 : ℝ)/2))
    (g (r v)) (r v) (derivWithin f J (r v)) (iteratedDerivWithin 2 f J (r v))
    (iteratedDerivWithin 3 f J (r v)) L (b (r v)) (N (r v)) ((r v)⁻¹)
    hU hU1 (by positivity) hd1
    (hgamma.trans (mul_le_mul_of_nonneg_right hDC (by positivity)))
    (hradius.trans (mul_le_mul_of_nonneg_right hDC hU.le)) hp hq hz hDL
    (hbar.trans hDC) (hnull.trans (mul_le_mul_of_nonneg_right hDC (by positivity)))
    (hrecip.trans (mul_le_mul_of_nonneg_right hDC (by positivity)))
  obtain ⟨eg1,eg2,eg3,eb1,eb2,eb3,eN1,eN2,eN3⟩ :=
    bondi_within_polynomials hJ hf hx0 hg hb hN (r v) (hmap hv)
  have hkg (j : ℝ) (F : ℝ)
      (hF : |F| ≤ K*(U^j+t^((1 : ℝ)/2)*U^(-(20 : ℝ)))) :
      |F| ≤ (K+D)*(U^j+t^((1 : ℝ)/2)*U^(-(20 : ℝ))) :=
    hF.trans (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+D) (by positivity))
  have hgi : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |iteratedDerivWithin j g J (r v)| ≤
        (K+D)*(U^(-2-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ))) := by
    intro j hj hj3
    interval_cases j <;> norm_num only [Nat.cast_ofNat] <;> apply hkg
    · rw [eg1]; convert hg1 using 1 <;> congr 1 <;> ring
    · rw [eg2]; convert hg2 using 1 <;> congr 1 <;> ring
    · rw [eg3]; convert hg3 using 1 <;> congr 1 <;> ring
  have hbi : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |iteratedDerivWithin j b J (r v)| ≤
        (K+D)*(U^(-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ))) := by
    intro j hj hj3
    interval_cases j <;> norm_num only [Nat.cast_ofNat] <;> apply hkg
    · rw [eb1]; convert hb1 using 1 <;> congr 1 <;> ring
    · rw [eb2]; convert hb2 using 1 <;> congr 1 <;> ring
    · rw [eb3]; convert hb3 using 1 <;> congr 1 <;> ring
  have hNi : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |iteratedDerivWithin j N J (r v)| ≤
        (K+D)*(U^(-1-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ))) := by
    intro j hj hj3
    interval_cases j <;> norm_num only [Nat.cast_ofNat] <;> apply hkg
    · rw [eN1]; convert hN1 using 1 <;> congr 1 <;> simp only [div_eq_mul_inv,mul_inv_rev,inv_pow] <;> ring
    · rw [eN2]; convert hN2 using 1 <;> congr 1 <;> simp only [div_eq_mul_inv,mul_inv_rev,inv_pow] <;> ring
    · rw [eN3]; convert hN3 using 1 <;> congr 1 <;> simp only [div_eq_mul_inv,mul_inv_rev,inv_pow] <;> ring
  have hfi : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |iteratedDerivWithin j f J (r v)| ≤
        (K+D)*(U^(-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ))) := by
    intro j hj hj3
    apply (hscalarD j hj hj3).trans
    have hjr : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
    have hm : U^(-3*(j : ℝ)) ≤ U^(-(20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
    have hw : U^(-(j : ℝ))+t^((1 : ℝ)/2)*U^(-3*(j : ℝ)) ≤
        U^(-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by positivity))
    exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ D)).trans
      (mul_le_mul_of_nonneg_right (by linarith : D ≤ K+D) (by positivity))
  exact ⟨hgi,hbi,hbar.trans (hDC.trans (by linarith)),hfi,hNi,
    hnull.trans (mul_le_mul_of_nonneg_right (hDC.trans (by linarith)) (by positivity))⟩

end CriticalCollapse.RiiEps
