module

public import CriticalCollapse.Proofs.RrChainC.StripSourceWidth
public import CriticalCollapse.Proofs.RrChainA.ApproximateEstimates

@[expose] public section
namespace CriticalCollapse.RrChainC
open Elem NCData GammaCe RrChainA Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE, parameter facts and §2.5):
the literal seam width obeys both powers used by the normalized
bootstrap. The cutoff and both coefficients precede the perturbation
and the cone data. -/
theorem strip2B_widthInputs {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ K ≥ (1 : ℝ), ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ {c eps V0 : ℝ}, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (_E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let x := (n : ℝ)⁻¹
      let a := 1-x/2
      let q := (n : ℝ)-1
      let rho := (6*x-x^2)/4
      let W := |epsilonVSeam n c Λ eps|
      let T := |uEps eps|
      0 < T ∧ 0 < W ∧ W ≤ 1 ∧ W ≤ K*T^rho ∧
        W^(2*q+2) ≤ K^(2*(n : ℝ))*T^(a+2) := by
  obtain ⟨K,hK,epsB,heB,heB1,H⟩ := strip2B_sourceWidth hn hΛ
  refine ⟨K,hK,epsB,heB,heB1,?_⟩
  intro c eps V0 hc he heB' D E x a q rho W T
  have hT : 0 < T := abs_pos.mpr (uEps_neg he).ne
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  obtain ⟨ha,hrho,_⟩ := strip2B_sourceExponents (eta := 0) hn hc
  change c^2 = a at ha
  change rho = (c^2+2)/(2*(n : ℝ)) at hrho
  obtain ⟨hW,_,hWidth⟩ := H c eps hc he heB'
  change W ≤ K*T^((c^2+2)/(2*(n : ℝ))) at hWidth
  rw [← hrho] at hWidth
  refine ⟨hT,hW,(rrP_actualVSeamUnit D E he).2,hWidth,?_⟩
  have hq : 2*q+2 = 2*(n : ℝ) := by dsimp [q]; ring
  have hpow : rho*(2*(n : ℝ)) = a+2 := by
    rw [hrho,← ha]
    field_simp
  rw [hq]
  calc
    _ ≤ (K*T^rho)^(2*(n : ℝ)) :=
      Real.rpow_le_rpow hW.le hWidth (by positivity)
    _ = _ := by rw [Real.mul_rpow (zero_le_one.trans hK) (Real.rpow_nonneg hT.le _),
      ← Real.rpow_mul hT.le,hpow]

end CriticalCollapse.RrChainC
