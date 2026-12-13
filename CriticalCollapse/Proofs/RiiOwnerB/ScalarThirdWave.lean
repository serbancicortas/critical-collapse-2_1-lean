module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarIntegrand

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802):
the literal differentiated scalar wave equation, with every commutation
proved within the source carrier at its interior-accumulation points. -/
theorem scalarThird_differentiated_wave {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {O R Φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D O R Φ)
    (hpi : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    2*R p*partialU D (partialV D (partialV D Φ)) p =
      -3*partialV D R p*partialU D (partialV D Φ) p-
        partialU D (partialV D R) p*partialV D Φ p-
        partialU D R p*partialV D (partialV D Φ) p-
        partialV D (partialV D R) p*partialU D Φ p := by
  have hR2 : ContDiffOn ℝ 2 R D := hsol.2.2.2.1.of_le (by norm_num)
  have hΦ2 : ContDiffOn ℝ 2 Φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hVΦ : ContDiffOn ℝ 2 (partialV D Φ) D := contDiffOn_partialV hsol.2.2.2.2.1 hsol.2.1
  have hUVΦ : ContDiffOn ℝ 1 (partialU D (partialV D Φ)) D := contDiffOn_partialU hVΦ hsol.2.1
  have hUΦ : ContDiffOn ℝ 1 (partialU D Φ) D := contDiffOn_partialU hΦ2 hsol.2.1
  have hUR : ContDiffOn ℝ 1 (partialU D R) D := contDiffOn_partialU hR2 hsol.2.1
  have hVR : ContDiffOn ℝ 1 (partialV D R) D := contDiffOn_partialV hR2 hsol.2.1
  have jR := (hR2.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have jUVΦ := (hUVΦ.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have jUΦ := (hUΦ.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have jVΦ := (hVΦ.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have jUR := (hUR.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have jVR := (hVR.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have heq : EqOn (fun q => 2*(R q*partialU D (partialV D Φ) q))
      (fun q => -(partialU D R q*partialV D Φ q+partialV D R q*partialU D Φ q)) D := by
    intro q hq
    have H := (hsol.2.2.2.2.2.2 q hq).1
    nlinarith only [H]
  have jA := (jR.mul jUVΦ).const_mul 2
  have jB := ((jUR.mul jVΦ).add (jVR.mul jUΦ)).neg
  change HasFDerivWithinAt (fun q => 2*(R q*partialU D (partialV D Φ) q)) _ D p at jA
  change HasFDerivWithinAt (fun q => -(partialU D R q*partialV D Φ q+partialV D R q*partialU D Φ q)) _ D p at jB
  have H := partialV_congr heq hp
  rw [partialV_eq_of_hasFDerivWithinAt jA (hsol.2.1 p hp),
    partialV_eq_of_hasFDerivWithinAt jB (hsol.2.1 p hp)] at H
  simp only [smul_apply,add_apply,neg_apply,smul_eq_mul] at H
  change 2*(R p*partialV D (partialU D (partialV D Φ)) p+
      partialU D (partialV D Φ) p*partialV D R p) =
    -(partialU D R p*partialV D (partialV D Φ) p+
      partialV D Φ p*partialV D (partialU D R) p+
      (partialV D R p*partialV D (partialU D Φ) p+
        partialU D Φ p*partialV D (partialV D R) p)) at H
  rw [← partialU_partialV_comm hVΦ hsol.2.1 hp (hpi hp),
    ← partialU_partialV_comm hR2 hsol.2.1 hp (hpi hp),
    ← partialU_partialV_comm hΦ2 hsol.2.1 hp (hpi hp)] at H
  nlinarith only [H]

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1802–1804):
continuous extensions of the actual differentiated-wave coefficients give
one joint extension of the mixed third scalar derivative. -/
theorem scalarThird_mixed_extension {Λ : ℝ} {D Q : Set (ℝ × ℝ)}
    {O R Φ R₀ U₀ V₀ UV₀ VV₀ A₀ B₀ H₀ S₀ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D O R Φ) (hpi : D ⊆ closure (interior D))
    (hDQ : D ⊆ Q)
    (hR : ContinuousOn R₀ Q) (hU : ContinuousOn U₀ Q) (hV : ContinuousOn V₀ Q)
    (hUV : ContinuousOn UV₀ Q) (hVV : ContinuousOn VV₀ Q) (hA : ContinuousOn A₀ Q)
    (hB : ContinuousOn B₀ Q) (hH : ContinuousOn H₀ Q) (hS : ContinuousOn S₀ Q)
    (hRpos : ∀ p ∈ Q, 0 < R₀ p)
    (eR : EqOn R₀ R D) (eU : EqOn U₀ (partialU D R) D) (eV : EqOn V₀ (partialV D R) D)
    (eUV : EqOn UV₀ (partialU D (partialV D R)) D) (eVV : EqOn VV₀ (partialV D (partialV D R)) D)
    (eA : EqOn A₀ (partialU D Φ) D) (eB : EqOn B₀ (partialV D Φ) D)
    (eH : EqOn H₀ (partialU D (partialV D Φ)) D) (eS : EqOn S₀ (partialV D (partialV D Φ)) D) :
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F Q ∧ EqOn F (partialU D (partialV D (partialV D Φ))) D := by
  let F : ℝ × ℝ → ℝ := fun p =>
    (-3*V₀ p*H₀ p-UV₀ p*B₀ p-U₀ p*S₀ p-VV₀ p*A₀ p)/(2*R₀ p)
  refine ⟨F,((((hV.const_mul (-3)).mul hH).sub (hUV.mul hB)).sub
    (hU.mul hS)).sub (hVV.mul hA) |>.div (hR.const_mul 2)
      (fun p hp => (mul_pos (by norm_num) (hRpos p hp)).ne'),?_⟩
  intro p hp
  dsimp only [F]
  rw [eR hp,eU hp,eV hp,eUV hp,eVV hp,eA hp,eB hp,eH hp,eS hp]
  apply (div_eq_iff (mul_pos (by norm_num) (eR hp ▸ hRpos p (hDQ hp))).ne').2
  have H := scalarThird_differentiated_wave hsol hpi hp
  nlinarith only [H]

end CriticalCollapse.RiiOwnerB
