module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalar
public import CriticalCollapse.Proofs.RiiOwnerB.SourceMajorants

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2, first displayed computation):
the actual differentiated transport integrand has exactly the three stated
terms. All derivatives are within the solution domain, including edges. -/
theorem secondScalar_integrand_expansion {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {O R Φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 2 Λ D O R Φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) (hr : 0 < R p) :
    partialV D (fun q => (1 / (2 * Real.sqrt (R q))) * partialV D R q * partialU D Φ q) p =
      -(partialV D R p ^ 2 * partialU D Φ p) / (4 * R p * Real.sqrt (R p)) +
        partialV D (partialV D R) p * partialU D Φ p / (2 * Real.sqrt (R p)) +
        partialV D R p * partialU D (partialV D Φ) p / (2 * Real.sqrt (R p)) := by
  have hR := (hsol.2.2.2.1.differentiableOn (by norm_num)) p hp
  have hs : 0 < Real.sqrt (R p) := Real.sqrt_pos.mpr hr
  have hscalar : HasDerivAt (fun x : ℝ => 1 / (2 * Real.sqrt x))
      (-1 / (4 * R p * Real.sqrt (R p))) (R p) := by
    have H := ((Real.hasDerivAt_sqrt hr.ne').const_mul 2).inv (mul_ne_zero (by norm_num) hs.ne')
    convert H using 1
    · ext x
      exact one_div _
    · field_simp
      nlinarith only [Real.sq_sqrt hr.le]
  have hquot := hscalar.comp_hasFDerivWithinAt p hR.hasFDerivWithinAt
  dsimp only [Function.comp_def] at hquot
  have hquotV : partialV D (fun q => 1 / (2 * Real.sqrt (R q))) p =
      (-1 / (4 * R p * Real.sqrt (R p))) * partialV D R p := by
    rw [partialV_eq_of_hasFDerivWithinAt hquot (hsol.2.1 p hp)]
    simp only [partialV, smul_apply, smul_eq_mul]
  have hdV := differentiableWithinAt_partialV
    (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hp
  have hdU := differentiableWithinAt_partialU hsol.2.2.2.2.1 hsol.2.1 hp
  rw [partialV_mul (f := fun q => (1 / (2 * Real.sqrt (R q))) * partialV D R q)
      (hsol.2.1 p hp) (hquot.differentiableWithinAt.mul hdV) hdU,
    partialV_mul (hsol.2.1 p hp) hquot.differentiableWithinAt hdV, hquotV,
    ← partialU_partialV_comm hsol.2.2.2.2.1 hsol.2.1 hp hpi]
  ring

/-- Graph node RII-D2PHI (RII-MAIN-GAPS §7.2, continuity paragraph): the
five already extended coefficient fields construct a continuous extension
of the actual differentiated scalar transport integrand. No derivative
of an extended solution is assumed. -/
theorem secondScalar_integrand_continuous_extension {Λ : ℝ} {D Q : Set (ℝ × ℝ)}
    {O R Φ R₀ V₀ VV₀ A₀ H₀ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D O R Φ) (hDQ : D ⊆ Q)
    (hpi : D ⊆ closure (interior D))
    (hR : ContinuousOn R₀ Q) (hV : ContinuousOn V₀ Q) (hVV : ContinuousOn VV₀ Q)
    (hA : ContinuousOn A₀ Q) (hH : ContinuousOn H₀ Q)
    (hRpos : ∀ p ∈ Q, 0 < R₀ p)
    (eR : EqOn R₀ R D) (eV : EqOn V₀ (partialV D R) D)
    (eVV : EqOn VV₀ (partialV D (partialV D R)) D)
    (eA : EqOn A₀ (partialU D Φ) D) (eH : EqOn H₀ (partialU D (partialV D Φ)) D) :
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G Q ∧
      EqOn G (partialV D (fun q =>
        (1 / (2 * Real.sqrt (R q))) * partialV D R q * partialU D Φ q)) D := by
  let G : ℝ × ℝ → ℝ := fun p =>
    -(V₀ p ^ 2 * A₀ p) / (4 * R₀ p * Real.sqrt (R₀ p)) +
      VV₀ p * A₀ p / (2 * Real.sqrt (R₀ p)) + V₀ p * H₀ p / (2 * Real.sqrt (R₀ p))
  have hd (p : ℝ × ℝ) (hp : p ∈ Q) : 2 * Real.sqrt (R₀ p) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hRpos p hp)).ne'
  refine ⟨G, ?_, ?_⟩
  · exact ((((hV.pow 2).mul hA).neg.div ((hR.const_mul 4).mul hR.sqrt)
      (fun p hp => mul_ne_zero (mul_ne_zero (by norm_num) (hRpos p hp).ne')
        (Real.sqrt_pos.mpr (hRpos p hp)).ne')).add
      ((hVV.mul hA).div (hR.sqrt.const_mul 2) hd)).add
      ((hV.mul hH).div (hR.sqrt.const_mul 2) hd)
  · intro p hp
    dsimp only [G]
    rw [eR hp, eV hp, eVV hp, eA hp, eH hp]
    exact (secondScalar_integrand_expansion hsol hp (hpi hp) (eR hp ▸ hRpos p (hDQ hp))).symm

end CriticalCollapse.RiiOwnerB
