module

public import CriticalCollapse.Proofs.CovRootA.Elementary

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.CovRootA

open Set Filter Topology Elem

/-- Graph node COV-IVT: the covering
conclusion with all unproved declared predecessor conclusions retained. The
D6 input includes every cutoff and cone-radius definition, not just Vflat>0.
The background and r0 are fixed before the radius being covered. -/
theorem covIvt_graph_of_inputs {n : ℕ}
    {uIn0 κ C_E V0 κ1 V6 Vsharp Vflat r0 : ℝ}
    {r : ℝ × ℝ → ℝ} {rhoStar vStar rInCone : ℝ → ℝ}
    (huIn0 : uIn0 < 0)
    (hD6CUTOFFS :
      κ1 = min (1 : ℝ) (κ / (2 * C_E)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ∧
      V6 = V0 ∧ Vsharp = min (κ1 * V0 / 2) V6 ∧
      Vsharp = κ1 * V0 / 2 ∧ Vflat = Vsharp / 2 ∧ Vflat ∈ Ioo 0 V0 ∧
      r0 = r (uIn0, Vflat) ∧ 0 < r0 ∧
      ∀ u1 ∈ Ico uIn0 0,
        rhoStar u1 = r (u1, 0) ∧ vStar u1 = 2 * rhoStar u1 ∧
        rInCone u1 = r (u1, Vflat))
    (hCOVR0 : 0 < r0)
    (hCOVBGCONT : ContDiffOn ℝ 4 (fun u => r (u, Vflat)) (Ico uIn0 0))
    (hCOVBGLIM :
      (∀ u ∈ Ico uIn0 0,
        |u| / 2 ≤ r (u, Vflat) ∧
          r (u, Vflat) ≤ |u| / 2 + C_E * |u| ^ (b0c n ^ 2 + 2)) ∧
      Tendsto (fun u => r (u, Vflat)) (𝓝[<] 0) (𝓝 0)) :
    ∀ rIn ∈ Ioo 0 r0, ∃ u1 ∈ Ioo uIn0 0, r (u1, Vflat) = rIn := by
  have hr0 : r0 = r (uIn0, Vflat) := hD6CUTOFFS.2.2.2.2.2.2.1
  have hcover := covIvt_of_inputs huIn0 hCOVBGCONT hCOVBGLIM
  intro rIn hrIn
  exact hcover rIn ⟨hrIn.1, hr0 ▸ hrIn.2⟩

end CriticalCollapse.CovRootA
