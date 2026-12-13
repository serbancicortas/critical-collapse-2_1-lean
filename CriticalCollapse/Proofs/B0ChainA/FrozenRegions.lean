module

public import CriticalCollapse.Proofs.B0ChainA.TraceRows
public import CriticalCollapse.Proofs.SmallB151.RegionIIInst

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0 Elem

/-- Graph node B0-HYP51 (BRANCH-ZERO L.8,L.20): the source matching curve
is the frozen Section 4 curve at the branch-zero parameters. -/
theorem hyp51_frozen_curve {n : ℕ} (hn : 4 ≤ n) (Λ u : ℝ) :
    b0vC n Λ u = vCurve (b0c n) Λ u := by
  rw [Riid288.vCurve_eq (sq_pos_of_pos (b0Par_c_pos n hn))]
  simp only [b0vC,b0K,b0z,Riid288.curveK,zC]
  ring

/-- Graph node B0-HYP51 (BRANCH-ZERO L.87): the physical Region II is
exactly the frozen Section 4 region, including its initial and curve edges. -/
theorem hyp51_frozen_region {n : ℕ} (hn : 4 ≤ n) (Λ uIn : ℝ) :
    B0.regionII n Λ uIn = CriticalCollapse.regionII (b0c n) Λ uIn := by
  ext p
  change (_ ∧ _ ∧ b0vC n Λ p.1 ≤ p.2 ∧ _) ↔ _
  rw [hyp51_frozen_curve hn]
  rfl

/-- Graph node B0-HYP51 (BRANCH-ZERO L.8,L.87): the physical V-chart
region and matching curve equal the frozen integration carriers. -/
theorem hyp51_frozen_chart {n : ℕ} (hn : 4 ≤ n) (Λ uIn : ℝ) :
    toUV n '' B0.regionII n Λ uIn = regionIIV n (b0c n) Λ uIn ∧
    ∀ u : ℝ, b0VC n Λ u = coordV n (vCurve (b0c n) Λ u) := by
  constructor
  · rw [hyp51_frozen_region hn]
    rfl
  · intro u
    unfold b0VC
    rw [hyp51_frozen_curve hn]
    rfl

end CriticalCollapse.B0ChainA
