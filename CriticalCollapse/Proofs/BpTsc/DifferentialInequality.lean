module

public import CriticalCollapse.Proofs.BpTsc.WeightedScalar
public import CriticalCollapse.Proofs.BpTsc.DifferentialAlgebra
public import CriticalCollapse.Proofs.BpTsc.RadiusThreshold

@[expose] public section

namespace CriticalCollapse.BpTsc

open Set Filter Model2
open scoped Topology

/-- Graph node BP-TSC#stepC-differential-inequality (BRANCH-POSITIVE L.424-445):
the exact mass-difference identity, strict lapse excess, logarithmic bound,
weighted ζ bound and η differential inequality hold throughout [u_a,u₁].
The derivatives at the endpoints are within this nondegenerate interval. -/
theorem bpTsc_stepC_differentialInequality
    {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {ua u₁ ub v₁ v₂ : ℝ} (hu₁ : u₁ ∈ Ioo ua ub) (hb1 : ub ≤ v₁) (h12 : v₁ < v₂)
    (hstrip : ∀ u ∈ Icc ua u₁, ∀ v ∈ Icc v₁ v₂,
      (u,v) ∈ D ∧ 0 < partialV D r (u,v))
    (hm₁ : ∀ u ∈ Icc ua u₁, 1 ≤ hawkingMass Λ D Ω2 r (u,v₁))
    (hgap : ∀ u ∈ Icc ua u₁, 0 < massDifference Λ D Ω2 r v₁ v₂ u) :
    ∀ u ∈ Icc ua u₁,
      derivWithin (massDifference Λ D Ω2 r v₁ v₂) (Icc ua u₁) u =
        -(4/renormLapse D Ω2 r (u,v₂)) *
          ((zeta D r φ u v₁ v₂)^2 + 2*zeta D r φ u v₁ v₂*amplitude D r φ (u,v₁) -
            lapseExcess D Ω2 r u v₁ v₂ * amplitude D r φ (u,v₁)^2) ∧
      0 < lapseExcess D Ω2 r u v₁ v₂ ∧
      eta Λ D Ω2 r v₁ v₂ u ≤
        Real.log (renormLapse D Ω2 r (u,v₂)/renormLapse D Ω2 r (u,v₁)) ∧
      (zeta D r φ u v₁ v₂)^2 ≤
        massDifference Λ D Ω2 r v₁ v₂ u * renormLapse D Ω2 r (u,v₂) *
          |partialU D r (u,v₂)| * (1/r (u,v₁)-1/r (u,v₂))/16 ∧
      eta Λ D Ω2 r v₁ v₂ u * (|partialU D r (u,v₂)|/(4*r (u,v₂))) *
          (8-(1+1/eta Λ D Ω2 r v₁ v₂ u)*(r (u,v₂)/r (u,v₁)-1)) ≤
        derivWithin (eta Λ D Ω2 r v₁ v₂) (Icc ua u₁) u := by
  intro u hu
  have hu1 : u < v₁ := hu.2.trans_lt (hu₁.2.trans_le hb1)
  have hseg := hstrip u hu
  have hp₁ := hseg v₁ ⟨le_rfl,h12.le⟩
  have hp₂ := hseg v₂ ⟨h12.le,le_rfl⟩
  have hr : ∀ v ∈ Icc v₁ v₂, 0 < r (u,v) := by
    intro v hv
    have hz := hdev.2.2.2.2.2.2.1 _ (hseg v hv).1
    apply lt_of_le_of_ne hz.1
    intro heq
    have he := hz.2.mp heq.symm
    change u = v at he
    linarith [hv.1]
  have hr₁ := hr v₁ ⟨le_rfl,h12.le⟩
  have hr₂ := hr v₂ ⟨h12.le,le_rfl⟩
  have hg₁ := gamma_pos hdev hp₁.1 hp₁.2
  have hg₂ := gamma_pos hdev hp₂.1 hp₂.2
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hE : 0 < eta Λ D Ω2 r v₁ v₂ u := div_pos (hgap u hu) (mul_pos hL (sq_pos_of_pos hr₂))
  have hlog := bpTsc_stepC_logBound hdev hΛ h12 hseg (hm₁ u hu) (hgap u hu)
  have hz := bpTsc_stepC_zetaBound hdev hΛ hu1 h12 hseg
  have hid := bpTsc_stepC_massIdentity hdev hp₁.1 hp₂.1 hp₁.2 hp₂.2
  have huniq := uniqueDiffOn_Icc hu₁.1 u hu
  have hmr := (mass_regular hdev).differentiableOn one_ne_zero
  have hdM := (traceU_derivative (hmr _ hp₂.1)
    (fun t ht => (hstrip t ht v₂ ⟨h12.le,le_rfl⟩).1)).sub
      (traceU_derivative (hmr _ hp₁.1) (fun t ht => (hstrip t ht v₁ ⟨le_rfl,h12.le⟩).1))
  have hdMeq : derivWithin (massDifference Λ D Ω2 r v₁ v₂) (Icc ua u₁) u =
      partialU D (hawkingMass Λ D Ω2 r) (u,v₂)-partialU D (hawkingMass Λ D Ω2 r) (u,v₁) :=
    hdM.derivWithin huniq
  have hdE := eta_hasDerivative hdev hu hΛ.ne
    (fun t ht => (hstrip t ht v₁ ⟨le_rfl,h12.le⟩).1)
    (fun t ht => (hstrip t ht v₂ ⟨h12.le,le_rfl⟩).1) hr₂.ne'
  refine ⟨hdMeq.trans hid,hlog.2,hlog.1,hz,?_⟩
  rw [hdE.derivWithin huniq]
  have hK : eta Λ D Ω2 r v₁ v₂ u ≤ lapseExcess D Ω2 r u v₁ v₂ :=
    hlog.1.trans (Real.log_le_sub_one_of_pos (div_pos hg₂ hg₁))
  have hM : massDifference Λ D Ω2 r v₁ v₂ u =
      eta Λ D Ω2 r v₁ v₂ u * (|Λ| * r (u,v₂)^2) := by
    dsimp [eta]
    rw [div_mul_cancel₀ _ (mul_ne_zero hL.ne' (pow_ne_zero 2 hr₂.ne'))]
  have halg := bpTsc_stepC_algebra hL hr₁ hr₂ hg₂ hE hM hK hid hz
  have hdu := BpMon4.gt08_duRadiusNegative hdev hΛ hp₂.1
  simpa only [etaIncomingRate,abs_of_neg hdu,sub_eq_add_neg,neg_mul,mul_neg,neg_div,neg_neg] using halg

end CriticalCollapse.BpTsc
