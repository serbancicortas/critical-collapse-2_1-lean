module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Proofs.MiscSmall.Agreement

@[expose] public section

namespace CriticalCollapse.NonColl

open Set C3xK Gt36Q.Gluing

/-- Definition 6.2, source L.2368–2377, with the graph's VP-8 reading
(STATEMENTS-S5-S6 §2.3): a backward classical C3 solution in a
centre-normalized chart has the prescribed logarithmic centre datum
and the three actual cone traces of Definition 6.1. The functions
Ω2c, rc, φc are the given cone data; this predicate does not assert their
construction, existence of a solution, or geometric maximality. On a
regional domain the traces are required on its intersection with the cone. -/
def IsBackwardSolution (c ε Λ uEps : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) (Ω2c rc φc : ℝ → ℝ) : Prop :=
  IsDoubleNullSolution 3 Λ D Ω2 r φ ∧
  HasCenterData D (phiCenterLog ((1 - ε) * c)) Ω2 r φ ∧
  ∀ v, (uEps, v) ∈ D →
    Ω2 (uEps, v) = Ω2c v ∧ r (uEps, v) = rc v ∧ φ (uEps, v) = φc v

/-- Graph node P:non-collapsing-data-definition (L.2371–2376), carrier
helper: the VP-8 backward-solution predicate supplies the source
equations, normalized centre data, explicit centre scalar formula and
all three cone traces, stated directly. Existence remains an obligation. -/
theorem nonCollapsingDataDefinition_sourceClauses
    {c ε Λ uEps : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    {Ω2c rc φc : ℝ → ℝ}
    (h : IsBackwardSolution c ε Λ uEps D Ω2 r φ Ω2c rc φc) :
    IsDoubleNullSolution 3 Λ D Ω2 r φ ∧
    HasCenterData D (phiCenterLog ((1 - ε) * c)) Ω2 r φ ∧
    (∀ u, (u, u) ∈ D → φ (u, u) = -((1 - ε) * c) * Real.log (-u)) ∧
    (∀ v, (uEps, v) ∈ D →
      Ω2 (uEps, v) = Ω2c v ∧ r (uEps, v) = rc v ∧ φ (uEps, v) = φc v) := by
  refine ⟨h.1, h.2.1, ?_, h.2.2⟩
  intro u hu
  exact (h.2.1.2 (u, u) hu rfl).2.1

/-- Graph node P:non-collapsing-data-definition (L.2377), agreement
adapter: a backward solution and forward solution with the same actual
cone data glue by the landed agreement theorem, retaining the entire
forward solution. This does not construct the backward piece or its
regular-centre gluing geometry from the mixed data. -/
theorem nonCollapsingDataDefinition_agreement
    {c ε Λ uEps b : ℝ} {DL DR : Set (ℝ × ℝ)}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} {Ω2c rc φc : ℝ → ℝ}
    (G : BN09Geometry DL DR uEps b)
    (hB : IsBackwardSolution c ε Λ uEps DL ΩL rL φL Ω2c rc φc)
    (hF : IsDoubleNullSolution 3 Λ DR ΩR rR φR)
    (hRCL : GluingRegularCentre Λ DL ΩL rL)
    (hRCR : GluingRegularCentre Λ DR ΩR rR)
    (hconeL : ∀ v ∈ Icc uEps b, (uEps, v) ∈ DL)
    (hconeR : ∀ v ∈ Icc uEps b,
      ΩR (uEps, v) = Ω2c v ∧ rR (uEps, v) = rc v ∧ φR (uEps, v) = φc v) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩL DL ∧ EqOn Ω ΩR DR ∧ EqOn r rL DL ∧ EqOn r rR DR ∧
      EqOn φ φL DL ∧ EqOn φ φR DR ∧
      ContDiffOn ℝ 3 Ω (DL ∪ DR) ∧ ContDiffOn ℝ 4 r (DL ∪ DR) ∧
      ContDiffOn ℝ 3 φ (DL ∪ DR) := by
  apply MiscSmall.nonCollapsingData_agreementWithFutureDevelopment G hB.1 hF hRCL hRCR
  · intro v hv
    exact (hB.2.2 v (hconeL v hv)).1.trans (hconeR v hv).1.symm
  · intro v hv
    exact (hB.2.2 v (hconeL v hv)).2.1.trans (hconeR v hv).2.1.symm
  · intro v hv
    exact (hB.2.2 v (hconeL v hv)).2.2.trans (hconeR v hv).2.2.symm

end CriticalCollapse.NonColl
