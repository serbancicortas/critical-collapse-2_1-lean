module

public import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarClosedSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set Filter Topology

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1799):
the actual weighted matching trace tends to zero at each C0-minus point,
with approach restricted to the actual source region. This makes explicit
the limit encoded by the full source theorem's continuous zero extension. -/
theorem dV2Phi_boundary_tendsto (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ∀ p ∈ coneC0Minus uIn,
        Tendsto (fun q => partialV P (fun z => Real.sqrt (R z)*partialV P Φ z)
          (uCurve c Λ (-|q.2|^(2*n)),q.2)) (𝓝[P] p) (𝓝 0) := by
  obtain ⟨U,hU,C,hC,H⟩ := dV2Phi_of_centerData n hn Λ hΛ A hA
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P R Φ p hp
  obtain ⟨T0,hT0,eT0,zT0⟩ := (H c hc uIn huIn Ω2 r φ hSol hData hCurve).2.2.1
  have ht : Tendsto T0 (𝓝[P] p) (𝓝 (T0 p)) :=
    (hT0 p (Or.inr hp)).mono_left (nhdsWithin_mono p subset_union_left)
  rw [zT0 p hp] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact eT0 hq

end CriticalCollapse.RiiOwnerB
