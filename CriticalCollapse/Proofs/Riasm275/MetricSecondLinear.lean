module

public import CriticalCollapse.Proofs.Riasm275.MetricSecondAlgebra

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756): actual
second partials respect the linear combination used in the Cartesian
metric decomposition, entirely within the original chart domain. -/
theorem cartesianSecond_linear_eval {E : Set (Fin 3 → ℝ)}
    {f A B C P : (Fin 3 → ℝ) → ℝ} {α β γ : ℝ}
    (hE : UniqueDiffOn ℝ E)
    (hA : DifferentiableOn ℝ A E) (hB : DifferentiableOn ℝ B E)
    (hC : DifferentiableOn ℝ C E) (hP : DifferentiableOn ℝ P E)
    (he : EqOn f (fun p => α*A p+β*B p+C p+γ*P p) E)
    {p : Fin 3 → ℝ} (hp : p ∈ E) (W Z : Fin 3 → ℝ)
    (hAZ : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ A E q Z) E p)
    (hBZ : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ B E q Z) E p)
    (hCZ : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ C E q Z) E p)
    (hPZ : DifferentiableWithinAt ℝ (fun q => fderivWithin ℝ P E q Z) E p) :
    fderivWithin ℝ (fun q => fderivWithin ℝ f E q Z) E p W =
      α*fderivWithin ℝ (fun q => fderivWithin ℝ A E q Z) E p W+
      β*fderivWithin ℝ (fun q => fderivWithin ℝ B E q Z) E p W+
      fderivWithin ℝ (fun q => fderivWithin ℝ C E q Z) E p W+
      γ*fderivWithin ℝ (fun q => fderivWithin ℝ P E q Z) E p W := by
  have hfirst : EqOn (fun q => fderivWithin ℝ f E q Z)
      (fun q => α*fderivWithin ℝ A E q Z+β*fderivWithin ℝ B E q Z+
        fderivWithin ℝ C E q Z+γ*fderivWithin ℝ P E q Z) E := by
    intro q hq
    have Hd := (((((hA q hq).hasFDerivWithinAt.const_mul α).add
      ((hB q hq).hasFDerivWithinAt.const_mul β)).add (hC q hq).hasFDerivWithinAt).add
      ((hP q hq).hasFDerivWithinAt.const_mul γ)).congr he (he hq)
    dsimp only
    rw [Hd.fderivWithin (hE _ hq)]
    simp
  have H := ((((hAZ.hasFDerivWithinAt.const_mul α).add
    (hBZ.hasFDerivWithinAt.const_mul β)).add hCZ.hasFDerivWithinAt).add
    (hPZ.hasFDerivWithinAt.const_mul γ)).congr hfirst (hfirst hp)
  rw [H.fderivWithin (hE _ hp)]
  simp

end CriticalCollapse.Riasm275.MetricBridge
