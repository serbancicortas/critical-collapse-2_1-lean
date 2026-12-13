module

public import CriticalCollapse.Proofs.RrChainC.ConeSlice
public import CriticalCollapse.Proofs.RiiOwnerB.C0FinalSource

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set GammaCe Elem

/-- Graph node RR-65-1 (arXiv v1 L.2362,L2326,L2664): the actual radius
identity on the outgoing cone implies its within-domain chart derivative.
The quotient lapse is invariant under this same chart. Both conclusions
are derived from the undifferentiated source identities. -/
theorem rr651_coneChart {n : ℕ} (hn : 1 ≤ n)
    {uEnd eps Λ uIn vC VC V0 : ℝ}
    (D : NonCollapsingInteriorData uEnd eps Λ)
    (E : NonCollapsingExteriorData D vC VC V0)
    (_hVC : VC < 0) (hV0 : 0 ≤ V0) (huIn : uIn ≤ uEnd)
    (hmatch : vC = inverseOutgoingChart n VC)
    (hSol : IsDoubleNullSolution 2 Λ
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      D.OmegaSq D.radius D.phi)
    (hradius : ∀ V ∈ Icc VC 0, V < 0 →
      E.radius (uEnd,V) = D.radius (Eiib299.chartW n (uEnd,V)))
    (hlapse : ∀ V ∈ Icc VC 0, V < 0 →
      E.OmegaSq (uEnd,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (uEnd,V))) :
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    ∀ V ∈ Ico VC 0,
      (uEnd,inverseOutgoingChart n V) ∈ S ∧
      partialV E.domain E.radius (uEnd,V) =
        (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          partialV S D.radius (uEnd,inverseOutgoingChart n V) ∧
      E.OmegaSq (uEnd,V)/partialV E.domain E.radius (uEnd,V) =
        D.OmegaSq (uEnd,inverseOutgoingChart n V)/
          partialV S D.radius (uEnd,inverseOutgoingChart n V) := by
  intro S
  have hchart (V : ℝ) (hV : V < 0) :
      Eiib299.chartW n (uEnd,V) = (uEnd,inverseOutgoingChart n V) := by
    simp only [Eiib299.chartW,inverseOutgoingChart,abs_of_neg hV]
  have hmap : ∀ V ∈ Ico VC 0, (uEnd,inverseOutgoingChart n V) ∈ S := by
    intro V hV
    have hp : (-V)^(2*n) ≤ (-VC)^(2*n) :=
      pow_le_pow_left₀ (by linarith [hV.2] : 0 ≤ -V) (by linarith [hV.1]) (2*n)
    have hv : uEnd ≤ inverseOutgoingChart n V := by
      have H := E.hvC.1
      rw [hmatch] at H
      dsimp [inverseOutgoingChart] at H ⊢
      linarith
    exact ⟨huIn,hv,neg_neg_of_pos (pow_pos (by linarith [hV.2] : 0 < -V) _)⟩
  intro V hV
  let b := V/2
  have hVb : V < b := by dsimp [b]; linarith [hV.2]
  have hb : b < 0 := by dsimp [b]; linarith [hV.2]
  have hseg : ∀ y ∈ Icc V b, (uEnd,inverseOutgoingChart n y) ∈ S :=
    fun y hy => hmap y ⟨hV.1.trans hy.1,hy.2.trans_lt hb⟩
  have hext : ∀ y ∈ Icc V b, (uEnd,y) ∈ E.domain :=
    fun y hy => E.cone y ⟨hV.1.trans hy.1,(hy.2.trans_lt hb).le.trans hV0⟩
  have hder := partialV_chart_change hVb hseg hext
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hmap V hV))
    (E.solution.2.2.2.1.differentiableOn (by norm_num) _
      (E.cone V ⟨hV.1,hV.2.le.trans hV0⟩))
    (inverseOutgoingChart_hasDerivAt n V)
    (fun y hy => (hradius y ⟨hV.1.trans hy.1,(hy.2.trans_lt hb).le⟩
      (hy.2.trans_lt hb)).trans (congrArg D.radius (hchart y (hy.2.trans_lt hb))))
  have hcast : ((2*n-1 : ℕ) : ℝ) = 2*(n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    ring
  have hJ : outgoingJacobian n V = 2*(n : ℝ)*|V|^(2*(n : ℝ)-1) := by
    rw [outgoingJacobian_sourceFormula n hV.2,hcast]
  rw [hJ] at hder
  refine ⟨hmap V hV,hder,?_⟩
  rw [hlapse V (Ico_subset_Icc_self hV) hV.2,hchart V hV.2,hder]
  have hJp : 0 < 2*(n : ℝ)*|V|^(2*(n : ℝ)-1) := by
    rw [← hJ]
    exact outgoingJacobian_pos hn hV.2
  exact mul_div_mul_left _ _ hJp.ne'

end CriticalCollapse.RrChainA
