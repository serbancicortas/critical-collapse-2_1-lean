module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GammaCe

/-- R63B-4 K5e and RR-F1-L1, identification of the anomaly jets
on two prescribed cone carriers with the same physical radius trace. -/
theorem r63b4_backgroundConeRadiusJets_congr {a b eps Λ : ℝ}
    (D E : NonCollapsingSolutionData a b eps Λ)
    (hRadius : ∀ v ∈ Icc a b, D.radiusEps (a,v) = E.radiusEps (a,v)) :
    let V := partialV D.domain
    let W := partialV E.domain
    ∀ v ∈ Icc a b,
      V D.radius (a,v) = W E.radius (a,v) ∧
      V (V D.radius) (a,v) = W (W E.radius) (a,v) ∧
      V (V (V D.radius)) (a,v) = W (W (W E.radius)) (a,v) := by
  intro V W
  have hEq : EqOn (fun v => D.radius (a,v)) (fun v => E.radius (a,v)) (Icc a b) :=
    fun v hv => ((D.radius_data v hv).symm.trans (hRadius v hv)).trans (E.radius_data v hv)
  have hStep {f g : ℝ × ℝ → ℝ}
      (hf : DifferentiableOn ℝ f D.domain) (hg : DifferentiableOn ℝ g E.domain)
      (heq : EqOn (fun v => f (a,v)) (fun v => g (a,v)) (Icc a b)) :
      EqOn (fun v => V f (a,v)) (fun v => W g (a,v)) (Icc a b) := by
    intro v hv
    have h1 := trace_hasDerivWithinAt D.cone (hf (a,v) (D.cone v hv))
    have h2 := trace_hasDerivWithinAt E.cone (hg (a,v) (E.cone v hv))
    exact (uniqueDiffOn_Icc D.hab v hv).eq_deriv _ h1
      (h2.congr_of_mem (fun _ hz => heq hz) hv)
  have hD₁ := contDiffOn_partialV (n := 3) D.solution.2.2.2.1 D.solution.2.1
  have hE₁ := contDiffOn_partialV (n := 3) E.solution.2.2.2.1 E.solution.2.1
  have hD₂ := contDiffOn_partialV (n := 2) hD₁ D.solution.2.1
  have hE₂ := contDiffOn_partialV (n := 2) hE₁ E.solution.2.1
  have hEq₁ := hStep (D.solution.2.2.2.1.differentiableOn (by norm_num))
    (E.solution.2.2.2.1.differentiableOn (by norm_num)) hEq
  have hEq₂ := hStep (hD₁.differentiableOn (by norm_num)) (hE₁.differentiableOn (by norm_num)) hEq₁
  have hEq₃ := hStep (hD₂.differentiableOn (by norm_num)) (hE₂.differentiableOn (by norm_num)) hEq₂
  exact fun _ hv => ⟨hEq₁ hv,hEq₂ hv,hEq₃ hv⟩

end CriticalCollapse.RrChainA
