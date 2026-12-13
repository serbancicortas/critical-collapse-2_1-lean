module

public import CriticalCollapse.Proofs.RrChainB.CommonRadial
public import CriticalCollapse.Proofs.RrChainB.CompactTaylor

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull

/-- Graph node RR-63-F, I-m (P63-65-RERUNS §3.6): the source's
positive outgoing radius derivative gives the actual closed radial image
and strict monotonicity. No independent image or inverse assumption is
needed, and both endpoint derivatives retain the original source domain. -/
theorem rr63F_sourceRadialImage {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {u a b : ℝ} (hr : ContDiffOn ℝ 1 r D)
    (hseg : ∀ t ∈ Icc a b, (u,t) ∈ D)
    (hpos : ∀ t ∈ Icc a b, 0 < partialV D r (u,t)) :
    StrictMonoOn (fun t => r (u,t)) (Icc a b) ∧
    (a ≤ b → (fun t => r (u,t)) '' Icc a b = Icc (r (u,a)) (r (u,b))) := by
  have hc : ContinuousOn (fun t => r (u,t)) (Icc a b) :=
    hr.continuousOn.comp (by fun_prop) hseg
  have hm : StrictMonoOn (fun t => r (u,t)) (Icc a b) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hc
      (f' := fun t => partialV D r (u,t))
    · intro t ht
      exact rr63Dc2I2_verticalDerivative
        (hr.differentiableOn (by norm_num) _ (hseg t (interior_subset ht)))
        (fun _ hx => hseg _ (interior_subset hx))
    · intro t ht
      exact hpos t (interior_subset ht)
  exact ⟨hm,fun hab => hc.image_Icc_of_monotoneOn hab hm.monotoneOn⟩

end CriticalCollapse.RrChainB
