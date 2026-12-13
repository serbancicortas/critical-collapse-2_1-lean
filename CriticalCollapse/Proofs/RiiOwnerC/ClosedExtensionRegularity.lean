module

public import CriticalCollapse.Proofs.RiiOwnerC.ClosedExtension
public import CriticalCollapse.Proofs.RiiOwnerC.ClosedMixedRegularity
public import CriticalCollapse.Proofs.RiiOwnerB.BoundaryBounds

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology

/-- The complete printed Region II pointwise estimates and closed C3 solution,
with positive radius and all three additional mixed-regularity clauses of the
frozen owner. No derivative or boundary-regularity hypothesis is assumed. -/
theorem regionII_extension_with_mixed_regularity
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
      ∃ UE > 0, ∃ CE > 0, ∀ c : ℝ,
        c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) → ∀ uIn ∈ Ico (-UE) 0,
        ∀ Ω r φ : ℝ × ℝ → ℝ,
        let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        IsDoubleNullSolution 2 Λ D Ω r φ →
        HasCenterData D (phiCenterLog c) Ω r φ →
      ∃ Ω2V rV φV : ℝ × ℝ → ℝ,
      let RV := regionIIV n c Λ uIn
      let P := RV ∪ coneC0Minus uIn
      let N : ℝ := n
      let α := alphaC c
      let dU := partialU P
      let dV := partialV P
      let γV : ℝ × ℝ → ℝ := fun q => Ω2V q / dV rV q
      let lΩV : ℝ × ℝ → ℝ := fun q => Real.log (Ω2V q)
      let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      IsDoubleNullSolution 3 Λ P Ω2V rV φV ∧
      (∀ p ∈ P, 0 < rV p) ∧
      ContDiffOn ℝ 2 (dU (dV φV)) P ∧
      ContDiffOn ℝ 2 (dU (dV lΩV)) P ∧
      ContDiffOn ℝ 3 (dU (dV rV)) P ∧
      (∀ p ∈ regionII c Λ uIn,
        rV (p.1, coordV n p.2) = r p ∧ φV (p.1, coordV n p.2) = φ p ∧
        Ω2V (p.1, coordV n p.2) = 2 * N * |coordV n p.2| ^ (2 * N - 1) * Ω p) ∧
      (∀ p ∈ RV,
        -- `C0 estimates II`
        CE⁻¹ * |p.1| ≤ rV p ∧ rV p ≤ CE * |p.1| ∧
        CE⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γV p ∧
        γV p ≤ CE * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ∧
        CE⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ≤ dV rV p ∧
        dV rV p ≤ CE * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ∧
        CE⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2V p ∧ Ω2V p ≤ CE * |p.1| ^ (c ^ 2) ∧
        -- `du phi leading asymptotic`
        |dU φV p - (c / |p.1|)| ≤ CE * |p.1| ^ (1 - α) ∧
        -- `bound for dV phi II`
        |dV φV p| ≤ CE * (|p.2| ^ (N - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |dU (dV φV) p| ≤ CE * (|p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ CE * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (uCV p.2, p.2)| ≤
          CE * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rV) p| ≤ CE * (|p.1| ^ (2 * c ^ 2 + 3) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 2)) ∧
        -- L.1732
        |dU (dU rV) p| ≤ CE * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ CE * (|p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φV)) p| ≤
          CE * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ CE * (|p.1| ^ (c ^ 2) + |p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          CE * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rV)) p| ≤ CE * |p.1| ^ (c ^ 2) ∧
        |dU (dV (dV rV)) p| ≤ CE * (|p.1| ^ (2 * c ^ 2 + 2) +
          |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rV)) p| ≤ CE * (|p.1| ^ (3 * c ^ 2 + 4) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤
          CE * (|p.1| ^ (3 * c ^ 2 + 7 / 2) + |p.2| ^ (N - 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ CE * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rV))) p| ≤ CE * (|p.1| ^ (4 * c ^ 2 + 5) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3))) := by
  obtain ⟨U,hU,C,hC,H⟩ := mainPropositionRegionII_extensionToC0Minus n hn Λ hΛ
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData
  obtain ⟨O,R,Φ,hClosed,hEq,hBounds⟩ := H c hc uIn huIn Ω r φ hSol hData
  let P := regionIIV n c Λ uIn ∪ coneC0Minus uIn
  have hrLower : ∀ p ∈ P, C⁻¹*|p.1| ≤ R p :=
    RiiOwnerB.regionII_boundary_le hn hc hΛ
      (continuousOn_const.mul continuous_fst.abs.continuousOn)
      hClosed.2.2.2.1.continuousOn (fun p hp => (hBounds p hp).1)
  have hrPos : ∀ p ∈ P, 0 < R p := by
    intro p hp
    have hu : p.1 < 0 := by
      rcases hp with hp | hp
      · exact ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).mp hp).2.1
      · exact hp.2.1
    exact (mul_pos (inv_pos.mpr hC) (abs_pos.mpr hu.ne)).trans_le (hrLower p hp)
  obtain ⟨hmφ,hmO,hmR⟩ := solution_mixed_regularity hClosed hrPos
  exact ⟨O,R,Φ,hClosed,hrPos,hmφ,hmO,hmR,hEq,hBounds⟩

end CriticalCollapse.RiiOwnerC
