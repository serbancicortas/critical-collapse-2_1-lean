module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Cont180.DnAlgebra2

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

private theorem partialV_trace_scale {D E : Set (ℝ × ℝ)}
    {a b k : ℝ} {f g : ℝ × ℝ → ℝ}
    (hab : a < b) (hD : ∀ v ∈ Icc a b, (a,v) ∈ D) (hE : ∀ v ∈ Icc a b, (a,v) ∈ E)
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g E)
    (heq : ∀ v ∈ Icc a b, g (a,v) = k * f (a,v)) :
    ∀ v ∈ Icc a b, partialV E g (a,v) = k * partialV D f (a,v) := by
  intro v hv
  have hd := GammaCe.trace_hasDerivWithinAt hD (hf _ (hD v hv))
  have he := GammaCe.trace_hasDerivWithinAt hE (hg _ (hE v hv))
  have hscaled := (hd.const_mul k).congr (fun w hw => heq w hw) (heq v hv)
  exact (uniqueDiffOn_Icc hab v hv).eq_deriv _ he hscaled

private theorem partialV_trace_scale_three {D E : Set (ℝ × ℝ)}
    {a b k : ℝ} {f g : ℝ × ℝ → ℝ}
    (hab : a < b) (hD : ∀ v ∈ Icc a b, (a,v) ∈ D) (hE : ∀ v ∈ Icc a b, (a,v) ∈ E)
    (hUD : UniqueDiffOn ℝ D) (hUE : UniqueDiffOn ℝ E)
    (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g E)
    (heq : ∀ v ∈ Icc a b, g (a,v) = k * f (a,v)) :
    ∀ v ∈ Icc a b, ∀ j : ℕ, j ≤ 3 →
      ((partialV E)^[j]) g (a,v) = k * ((partialV D)^[j]) f (a,v) := by
  have hf1 := contDiffOn_partialV (n := 2) hf hUD
  have hg1 := contDiffOn_partialV (n := 2) hg hUE
  have hf2 := contDiffOn_partialV (n := 1) hf1 hUD
  have hg2 := contDiffOn_partialV (n := 1) hg1 hUE
  have h1 := partialV_trace_scale hab hD hE (hf.differentiableOn (by norm_num))
    (hg.differentiableOn (by norm_num)) heq
  have h2 := partialV_trace_scale hab hD hE (hf1.differentiableOn (by norm_num))
    (hg1.differentiableOn (by norm_num)) h1
  have h3 := partialV_trace_scale hab hD hE (hf2.differentiableOn (by norm_num))
    (hg2.differentiableOn (by norm_num)) h2
  intro v hv j hj
  interval_cases j
  · exact heq v hv
  · exact h1 v hv
  · exact h2 v hv
  · exact h3 v hv

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.2–5.3), input transfer
on the prescribed outgoing characteristic. Every pure outgoing scalar
and radius derivative read by BCL agrees with the corresponding
background derivative, with the factor 1-eps for the scalar. These
are the within-domain derivatives of the original fields and include
both endpoints of the closed cone. -/
theorem rieBC3_outgoing_jets_onCEps {a b eps Lambda : ℝ}
    (S : GammaCe.NonCollapsingSolutionData a b eps Lambda) :
    ∀ v ∈ Icc a b, ∀ j : ℕ, j ≤ 3 →
      ((partialV S.domainEps)^[j]) S.phiEps (a,v) =
        (1-eps) * ((partialV S.domain)^[j]) S.phi (a,v) ∧
      ((partialV S.domainEps)^[j]) S.radiusEps (a,v) =
        ((partialV S.domain)^[j]) S.radius (a,v) := by
  have hs := partialV_trace_scale_three S.hab S.cone S.coneEps S.solution.2.1 S.solutionEps.2.1
    S.solution.2.2.2.2.1 S.solutionEps.2.2.2.2.1 S.scalar_data
  have hR := partialV_trace_scale_three (k := 1) S.hab S.cone S.coneEps
    S.solution.2.1 S.solutionEps.2.1
    (S.solution.2.2.2.1.of_le (by norm_num)) (S.solutionEps.2.2.2.1.of_le (by norm_num))
    (fun v hv => by simpa only [one_mul] using S.radius_data v hv)
  intro v hv j hj
  exact ⟨hs v hv j hj, by simpa only [one_mul] using hR v hv j hj⟩

end CriticalCollapse.RiEps
