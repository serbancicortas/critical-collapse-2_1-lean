module

public import CriticalCollapse.Proofs.Mgp282.StepCCalculus
public import CriticalCollapse.Proofs.Mgp282.StepCStart

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set BondiS210

/-- Graph node MG-PSI-REG#stepCD, Step C (MASS-GAP L601–607): the
first expanded distributional identity, in the equivalent source flux
form r gamma-bar ∂_r w. The right side is its classical continuous
second radial source derivative, equal to r^(-1/2)G. This is Step C;
the passage to the weighted Ψ transport equation in Step D is separate. -/
theorem mgPsiRegStepC {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q) (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let w := bondiW D r φ (P \ centerLine)
    let X := bondiX D r φ (P \ centerLine)
    let gb := bondiGamBar D r (P \ centerLine)
    3 • regularDist U (partialU U (partialV U w)) +
      2 • distMulRadius (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (1, 0)
        (regularDist U (partialV U (partialV U w)))) -
      Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1)
        (Distribution.lineDerivCLM (n := ⊤) (k := ⊤) (0, 1)
          (regularDist U (fun p => p.2 * gb p * partialV U w p))) =
      regularDist U (fun q => q.2 ^ (-1 / 2 : ℝ) * sourceG U gb X q) := by
  dsimp only
  let U := bondiImage D r (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let gb := bondiGamBar D r (P \ centerLine)
  have hu := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_, hX, hXr, _, hw, hwr, _, _, hwuR, hgb, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hB := sourceB_regular hu hgb.2.1 hgb.2.2.1 hgb.2.2.2
  have hStepB := mgPsiRegStepB hΛ h hf hP hpast hv hSU
  have hK : DifferentiableOn ℝ (fun p => sourceB U gb p * X p) U :=
    fun p hp => (hB.1 p hp).mul (hX.1 p hp)
  have heK : EqOn (partialV U (fun p => sourceB U gb p * X p))
      (fun p => partialV U (sourceB U gb) p * X p + sourceB U gb p * partialV U X p) U :=
    fun p hp => DoubleNull.partialV_mul (hu p hp) (hB.1 p hp) (hX.1 p hp)
  have hKr : DifferentiableOn ℝ (partialV U (fun p => sourceB U gb p * X p)) U := by
    intro q hq
    exact (((hB.2.1 q hq).mul (hX.1 q hq)).add
      ((hB.1 q hq).mul (hXr.1 q hq))).congr (fun p hp => heK hp) (heK hq)
  have hKrr : ContinuousOn (partialV U (partialV U (fun p => sourceB U gb p * X p))) U :=
    (((hB.2.2.mul hX.1.continuousOn).add
      ((continuousOn_const.mul hB.2.1.continuousOn).mul hXr.1.continuousOn)).add
      (hB.1.continuousOn.mul hXr.2)).congr
        (fun q hq => product_partialV_two hu hB.1 hX.1 hB.2.1 hXr.1 hq)
  have hm := wave_derivative_distribution (F := fun p => p.2 * gb p * partialV U w p) hw.1 hStepB.2.2.2.1 hwr.1 hwuR hwr.2
    (fun p hp => (differentiableWithinAt_snd.mul (hgb.1 p hp)).mul (hwr.1 p hp))
    hStepB.2.2.2.2.1 hK hKr hKrr hStepB.2.1
  rw [hm]
  apply regularDist_congr
  rintro _ ⟨p, hp, rfl⟩
  have hz := h.2.2.2.2.2.2.1 p (hP hp.1)
  have hr : 0 < r p := lt_of_le_of_ne hz.1 (fun he => hp.2 (hz.2.mp he.symm))
  exact sourceG_unweighted hr

end CriticalCollapse.Mgp282
