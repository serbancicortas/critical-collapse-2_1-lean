module

public import CriticalCollapse.Proofs.RrChainD.RaychaudhuriJets
public import CriticalCollapse.Proofs.RrChainC.DataTransfer

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.3, G2alg): the complete
first radius weight times the first lapse weight fits the second radius
weight. This is valid for all real m>=4 and includes the w=0 edge. -/
theorem strip2G_radiusLapseProduct {U W a m : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hW : 0 ≤ W) (hW1 : W ≤ 1)
    (ha : 0 ≤ a) (hm : 4 ≤ m) :
    (U^(a+2)+W^(2*m-1)) * (U^(a+1)+W^(m-1-m/(a+2))) ≤
      2*(U^(2*a+3)+U^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)) := by
  have hUa : U^(a+1) ≤ 1 := Real.rpow_le_one hU.le hU1 (by linarith)
  have hWexp : W^(2*m-1) ≤ W^(2*m-2) :=
    Real.rpow_le_rpow_of_exponent_ge_of_imp hW hW1 (by linarith) (by intro _ H; linarith)
  have hcross : W^(2*m-1)*U^(a+1) ≤ W^(2*m-2) := by
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hW _) hUa).trans hWexp
  have hdiv : m/(a+2) ≤ m/2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hquot : 0 ≤ m-m/(a+2) := by linarith
  have hWprod : W^(2*m-1)*W^(m-1-m/(a+2)) ≤ W^(2*m-2) := by
    rw [← Real.rpow_add_of_nonneg hW (by linarith) (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_ge_of_imp hW hW1 (by linarith) (by intro _ H; linarith)
  have hUU : U^(a+2)*U^(a+1) = U^(2*a+3) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have h0 : 0 ≤ U^(2*a+3)+U^(a+2)*W^(m-1-m/(a+2)) := by positivity
  nlinarith only [hcross,hWprod,hUU,h0]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.3): G2 follows from
the actual Raychaudhuri equation and the G0/G1/lapse pointwise rows.
The explicit coefficient depends only on their common source coefficient;
no second-radius-derivative estimate is assumed. -/
theorem strip2G_radiusSecondBound {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) {a m C : ℝ}
    (hU : 0 < |p.1|) (hU1 : |p.1| ≤ 1) (hW1 : |p.2| ≤ 1)
    (ha : 0 ≤ a) (hm : 4 ≤ m) (hC : 0 ≤ C)
    (hrV : |partialV D r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*m-1)))
    (hl : |partialV D (fun q => Real.log (Ω q)) p| ≤
      C*(|p.1|^(a+1)+|p.2|^(m-1-m/(a+2))))
    (hr : |r p| ≤ C*|p.1|)
    (hf : |partialV D φ p| ≤ C*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2))) :
    |partialV D (partialV D r) p| ≤
      2*(C^2+C^3)*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(m-1-m/(a+2))+|p.2|^(2*m-2)) := by
  rw [strip2G_radiusRaychaudhuri hsol hp]
  have hprod := strip2G_radiusLapseProduct hU hU1 (abs_nonneg p.2) hW1 ha hm
  have hsq := RrChainC.strip2Dt_radiusSecondProduct (a := a) (m := m) hU (abs_nonneg p.2)
  have H1 : |partialV D r p * partialV D (fun q => Real.log (Ω q)) p| ≤
      C^2*((|p.1|^(a+2)+|p.2|^(2*m-1)) *
        (|p.1|^(a+1)+|p.2|^(m-1-m/(a+2)))) := by
    rw [abs_mul]
    convert mul_le_mul hrV hl (abs_nonneg _) (by positivity) using 1; ring
  have hfsq : (partialV D φ p)^2 ≤
      C^2*(|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2))^2 := by
    have H := mul_self_le_mul_self (abs_nonneg (partialV D φ p)) hf
    simpa only [mul_pow, sq_abs, ← pow_two] using H
  have H2 : |r p * (partialV D φ p)^2| ≤
      C^3*(|p.1| * (|p.1|^(a+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2))^2) := by
    simp only [abs_mul, abs_pow, sq_abs]
    convert mul_le_mul hr hfsq (sq_nonneg _) (by positivity) using 1; ring
  have H1' := mul_le_mul_of_nonneg_left hprod (sq_nonneg C)
  have H2' := mul_le_mul_of_nonneg_left hsq (pow_nonneg hC 3)
  have Htri := abs_sub (partialV D r p * partialV D (fun q => Real.log (Ω q)) p)
    (r p * (partialV D φ p)^2)
  nlinarith only [H1, H2, H1', H2', Htri]

end CriticalCollapse.RrChainD
