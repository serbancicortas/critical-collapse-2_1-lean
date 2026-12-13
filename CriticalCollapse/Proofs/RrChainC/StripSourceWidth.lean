module

public import CriticalCollapse.Proofs.RrChainA.Parameters

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.9): the inverse-index
powers in the uniform energy cutoffs agree with the printed source
powers at the source value of c. This also identifies the geometric
width exponent and the logarithmic bootstrap exponent. -/
theorem strip2B_sourceExponents {n : ℕ} (hn : 4 ≤ n) {c eta : ℝ}
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) :
    let x := (n : ℝ)⁻¹
    let rho := (6*x-x^2)/4
    c^2 = 1-x/2 ∧ rho = (c^2+2)/(2*(n : ℝ)) ∧
      rho-eta = 2-c^2*(c^2+1)-eta ∧
      2+x/2-x^2/8-2*eta = 2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2)-2*eta ∧
      (5*x-x^2)/4-2*eta = (5*(n : ℝ)-1)/(4*(n : ℝ)^2)-2*eta := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  dsimp only
  rw [hc]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> (field_simp [hn0] <;> ring)

/-- Graph node STRIP2-B (STRIP2-CLOSE, parameter facts before §1):
the landed perturbed seam comparison gives the width with the
background exponent. The common constant and epsilon threshold
precede the perturbation. The width is strictly positive. -/
theorem strip2B_sourceWidth {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ K ≥ 1, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → 0 < eps → eps ≤ epsB →
        let T := |uEps eps|
        let W := |epsilonVSeam n c Λ eps|
        let rho := (c^2+2)/(2*(n : ℝ))
        0 < W ∧ K⁻¹*T^rho ≤ W ∧ W ≤ K*T^rho := by
  obtain ⟨C,hC,epsB,hB,hB1,H⟩ := RrChainA.regionIIEpsilonPart2_parameterComparabilities hn hΛ
  let K := max 1 (2*C)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hCK : 2*C ≤ K := le_max_right _ _
  refine ⟨K,hK1,epsB,hB,hB1,?_⟩
  intro c eps hc he heB T W rho
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn2 : 0 < 2*(n : ℝ) := by positivity
  have hc1 : c^2 ≤ 1 := by rw [hc]; exact (div_le_iff₀ hn2).mpr (by linarith)
  have he1 : eps ≤ 1 := heB.trans (hB1.trans (by norm_num))
  have hu := uEps_neg he
  have hT : 0 < T := abs_pos.mpr hu.ne
  have hT1 : T ≤ 1 := by
    dsimp [T]
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hu1 : -1 ≤ uEps eps := by
    change |uEps eps| ≤ 1 at hT1
    rw [abs_of_neg hu] at hT1
    linarith
  have hv : epsilonVSeam n c Λ eps ≤ 0 :=
    neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨⟨hl,hh⟩,hstrip⟩ := H c eps hc he heB
  have hp : (uEps eps,0) ∈ strip2 (uEps eps) (uEps eps) (epsilonVSeam n c Λ eps) :=
    ⟨le_rfl,le_rfl,hv,le_rfl⟩
  let beta := c^2*(eps-2)/(2*(n : ℝ))
  have hbeta : |beta| ≤ 1 := by
    dsimp [beta]
    rw [abs_div,abs_of_pos hn2,abs_mul,abs_of_nonneg (sq_nonneg c),
      abs_of_nonpos (by linarith : eps-2 ≤ 0)]
    apply (div_le_one hn2).mpr
    have ht := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ -(eps-2) by linarith)
    linarith
  obtain ⟨hbl,hbh⟩ := (hstrip (uEps eps) hu1 hu (uEps eps,0) hp).2.1 beta
  change (2 : ℝ)^(-|beta|) ≤ T^(beta*eps) at hbl
  change T^(beta*eps) ≤ (2 : ℝ)^|beta| at hbh
  have hbl' : (2 : ℝ)⁻¹ ≤ T^(beta*eps) :=
    (show (2 : ℝ)⁻¹ ≤ (2 : ℝ)^(-|beta|) by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans hbl
  have hbh' : T^(beta*eps) ≤ 2 :=
    hbh.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hbeta).trans_eq (Real.rpow_one 2))
  have hexp : ((cEps c eps)^2+2)/(2*(n : ℝ)) = rho+beta*eps := by
    dsimp [rho,beta,cEps]
    ring
  change C⁻¹*T^(((cEps c eps)^2+2)/(2*(n : ℝ))) ≤ W at hl
  change W ≤ C*T^(((cEps c eps)^2+2)/(2*(n : ℝ))) at hh
  rw [hexp,Real.rpow_add hT] at hl hh
  have hKinv : K⁻¹ ≤ (2*C)⁻¹ := inv_anti₀ (by positivity) hCK
  have hlo : K⁻¹*T^rho ≤ W := calc
    _ ≤ (2*C)⁻¹*T^rho := mul_le_mul_of_nonneg_right hKinv (by positivity)
    _ = C⁻¹*(T^rho*(2 : ℝ)⁻¹) := by rw [mul_inv_rev]; ring
    _ ≤ C⁻¹*(T^rho*T^(beta*eps)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbl' (by positivity)) (by positivity)
    _ ≤ W := hl
  have hhi : W ≤ K*T^rho := calc
    _ ≤ C*(T^rho*T^(beta*eps)) := hh
    _ ≤ C*(T^rho*2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbh' (by positivity)) hC.le
    _ = (2*C)*T^rho := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCK (by positivity)
  exact ⟨(show 0 < K⁻¹*T^rho by positivity).trans_le hlo,hlo,hhi⟩

end CriticalCollapse.RrChainC
