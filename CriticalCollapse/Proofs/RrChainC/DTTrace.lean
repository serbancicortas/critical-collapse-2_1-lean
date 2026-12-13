module

public import CriticalCollapse.Proofs.RrChainC.DTActual

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe DoubleNull RrChainB

/-- Graph node STRIP2-DT (STRIP2-CLOSE §3.2): the first three closed
cone derivatives are exactly the frozen outgoing partial derivatives,
including the endpoints; no ambient derivative is substituted. -/
theorem strip2Dt_traceJets {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u a b : ℝ} (hab : a < b) (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) (hcone : ∀ V ∈ Icc a b, (u,V) ∈ D) :
    EqOn (derivWithin (fun V => f (u,V)) (Icc a b))
      (fun V => partialV D f (u,V)) (Icc a b) ∧
    EqOn (derivWithin (derivWithin (fun V => f (u,V)) (Icc a b)) (Icc a b))
      (fun V => partialV D (partialV D f) (u,V)) (Icc a b) ∧
    EqOn (derivWithin (derivWithin (derivWithin (fun V => f (u,V)) (Icc a b)) (Icc a b)) (Icc a b))
      (fun V => partialV D (partialV D (partialV D f)) (u,V)) (Icc a b) := by
  have hf1 : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV hf hD
  have hf2 : ContDiffOn ℝ 1 (partialV D (partialV D f)) D := contDiffOn_partialV hf1 hD
  have H1 : EqOn (derivWithin (fun V => f (u,V)) (Icc a b))
      (fun V => partialV D f (u,V)) (Icc a b) := by
    intro V hV
    exact (trace_hasDerivWithinAt hcone (hf.differentiableOn (by norm_num) _ (hcone V hV))).derivWithin
      (uniqueDiffOn_Icc hab V hV)
  have H2 : EqOn (derivWithin (derivWithin (fun V => f (u,V)) (Icc a b)) (Icc a b))
      (fun V => partialV D (partialV D f) (u,V)) (Icc a b) := by
    intro V hV
    rw [derivWithin_congr H1 (H1 hV)]
    exact (trace_hasDerivWithinAt hcone (hf1.differentiableOn (by norm_num) _ (hcone V hV))).derivWithin
      (uniqueDiffOn_Icc hab V hV)
  refine ⟨H1,H2,?_⟩
  intro V hV
  rw [derivWithin_congr H2 (H2 hV)]
  exact (trace_hasDerivWithinAt hcone (hf2.differentiableOn (by norm_num) _ (hcone V hV))).derivWithin
    (uniqueDiffOn_Icc hab V hV)

/-- Graph node STRIP2-DT (Definition 6.1 and STRIP2-CLOSE §3.2): the
unchanged radius and scaled scalar data imply the same identities for
every finite renormalized outgoing jet on the actual closed cone. -/
theorem strip2Dt_actualDataJets {uEnd eps Λ vC VC V0 a : ℝ}
    {D : NonCollapsingInteriorData uEnd eps Λ} (E : NonCollapsingExteriorData D vC VC V0)
    (k : ℕ) :
    EqOn ((hatDerivative (coneLogJacobian E a) (Icc VC V0))^[k]
      (fun V => E.radiusEps (uEnd,V)))
      ((hatDerivative (coneLogJacobian E a) (Icc VC V0))^[k]
      (fun V => E.radius (uEnd,V))) (Icc VC V0) ∧
    EqOn ((hatDerivative (coneLogJacobian E a) (Icc VC V0))^[k]
      (fun V => E.phiEps (uEnd,V)))
      (fun V => (1-eps)*((hatDerivative (coneLogJacobian E a) (Icc VC V0))^[k]
      (fun V => E.phi (uEnd,V))) V) (Icc VC V0) := by
  induction k with
  | zero => exact ⟨E.radius_data,E.scalar_data⟩
  | succ k ih =>
    constructor
    · intro V hV
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      simp only [hatDerivative] at ih ⊢
      rw [derivWithin_congr ih.1 (ih.1 hV)]
    · intro V hV
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      simp only [hatDerivative] at ih ⊢
      rw [derivWithin_congr ih.2 (ih.2 hV),derivWithin_const_mul_field]
      ring

end CriticalCollapse.RrChainC
