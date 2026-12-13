module

public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergy

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8, (b2), (b3), (q1)).
Cauchy–Schwarz on the closed matching triangle uses the dissipative
incoming weight on the P factor. The outgoing coefficient, the scalar
forcing, and the reverse coupling each fit in the second factor. -/
theorem rr64c1_dissipativeBulkCauchy {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hNeg : ∀ p ∈ S, p.1 < 0)
    {P F : ℝ × ℝ → ℝ} (hP : ContinuousOn P S) (hF : ContinuousOn F S) :
    (∫ p in S, |P p| * |F p|) ≤
      Real.sqrt (∫ p in S, (P p)^2/|p.1|) *
      Real.sqrt (∫ p in S, |p.1| *(F p)^2) := by
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  let f : ℝ × ℝ → ℝ := fun p => P p/Real.sqrt |p.1|
  let g : ℝ × ℝ → ℝ := fun p => Real.sqrt |p.1| *F p
  have hRoot : ContinuousOn (fun p : ℝ × ℝ => Real.sqrt |p.1|) S :=
    Real.continuous_sqrt.comp continuous_fst.abs |>.continuousOn
  have hPos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < Real.sqrt |p.1| :=
    Real.sqrt_pos.2 (abs_pos.mpr (hNeg p hp).ne)
  have hf : ContinuousOn f S := hP.div hRoot (fun p hp => (hPos p hp).ne')
  have hg : ContinuousOn g S := hRoot.mul hF
  have hfi : Integrable (fun p => (f p)^2) μ := (hf.pow 2).integrableOn_compact hS
  have hgi : Integrable (fun p => (g p)^2) μ := (hg.pow 2).integrableOn_compact hS
  have hfp : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable hS.measurableSet)).2 hfi
  have hgp : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq (hg.aestronglyMeasurable hS.measurableSet)).2 hgi
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
    (by norm_num [Real.holderConjugate_iff])
    (by simpa using hfp) (by simpa using hgp)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hCS
  have hProd : (∫ p in S, |f p| *|g p|) = ∫ p in S, |P p| *|F p| := by
    apply setIntegral_congr_fun hS.measurableSet
    intro p hp
    dsimp [f,g]
    rw [abs_div, abs_mul, abs_of_pos (hPos p hp)]
    field_simp [(hPos p hp).ne']
  have hP2 : (∫ p in S, (f p)^2) = ∫ p in S, (P p)^2/|p.1| := by
    apply setIntegral_congr_fun hS.measurableSet
    intro p hp
    dsimp [f]
    rw [div_pow, Real.sq_sqrt (abs_nonneg _)]
  have hF2 : (∫ p in S, (g p)^2) = ∫ p in S, |p.1| *(F p)^2 := by
    apply setIntegral_congr_fun hS.measurableSet
    intro p hp
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  change (∫ p in S, |f p| *|g p|) ≤
    Real.sqrt (∫ p in S, (f p)^2) * Real.sqrt (∫ p in S, (g p)^2) at hCS
  rwa [hProd,hP2,hF2] at hCS

end CriticalCollapse.RrChainE
