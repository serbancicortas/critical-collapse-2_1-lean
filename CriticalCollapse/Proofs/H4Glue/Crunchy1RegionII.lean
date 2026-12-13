module

public import CriticalCollapse.Proofs.H4Glue.RadiusReconstruction
public import CriticalCollapse.Proofs.H4Glue.InteriorRegionII
public import CriticalCollapse.Proofs.RiiOwnerC.RegionIIExistenceProof

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set Filter
open scoped Topology ContDiff

/-- Graph node H4-R4II (H4-CHECK L104–106,285): instantiate the landed
full Region II proof and reconstruct the printed uniform fourth-radius bound
from its lower-order estimates. No predecessor is assumed. -/
theorem h4R4II_source
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) Ω r φ ∧
        ∀ p ∈ regionIIV n c Λ uIn,
          |((partialV (regionIIV n c Λ uIn ∪ coneC0Minus uIn))^[4] r) p| ≤
            C * (|p.1| ^ (4 * c ^ 2 + 5) +
              |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n:ℝ) - 2) *
                |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-(1/2):ℝ) +
              |p.2| ^ ((n:ℝ) - 3)) := by
  apply h4R4II_reconstructed_from_full_regionII_of_inputs n hn c hc hcn Λ hΛ
  obtain ⟨U,hU,C,hC,H⟩ := RiiOwnerC.regionIIExistence_proof n hn c hc hcn Λ hΛ
  refine ⟨U,hU,C,hC,?_⟩
  intro uin huin
  obtain ⟨Ω,r,φ,ΩV,rV,φV,h⟩ := H uin huin
  exact ⟨Ω,r,φ,ΩV,rV,φV,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1⟩

/-- Graph node H4-AREA#interior-smooth (H4-CHECK L44–49,271): the landed
full Region II proof supplies the actual native solution and its finite barred
radius endpoint, including the one-sided smooth centre. -/
theorem h4Area_interiorSmooth_source
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uin ∈ Ico (-U) 0,
      ∃ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (B0.b0D uin) Ω r φ ∧
        HasCenterData (B0.b0D uin) (phiCenterLog c) Ω r φ ∧
        (ContDiffOn ℝ ∞ Ω (B0.b0D uin) ∧
          ContDiffOn ℝ ∞ r (B0.b0D uin) ∧ ContDiffOn ℝ ∞ φ (B0.b0D uin)) ∧
        (∀ p ∈ B0.b0D uin, 0 < partialV (B0.b0D uin) r p) ∧
        IsDoubleNullSolution 3 Λ (regionIIV n c Λ uin ∪ coneC0Minus uin) ΩV rV φV ∧
        (∀ p ∈ regionII c Λ uin,
          rV (p.1,coordV n p.2) = r p ∧ φV (p.1,coordV n p.2) = φ p) ∧
        ∀ ε : ℝ, 0 < ε → uin ≤ Elem.uEps ε →
          let u := Elem.uEps ε
          let R := fun v => r (u,v)
          let J := Ico u 0
          let f := fun ρ => (1-ε)*φ (u,Function.invFunOn R J ρ)
          Tendsto R (𝓝[<] 0) (𝓝 (rV (u,0))) ∧
          R '' J = Ico 0 (rV (u,0)) ∧
          0 < rV (u,0) ∧
          ContDiffOn ℝ ∞ f (Ico 0 (rV (u,0))) ∧
          ContDiffWithinAt ℝ ∞ f (Ico 0 (rV (u,0))) 0 := by
  apply h4Area_interiorSmooth_from_full_regionII_of_inputs n hn c hcn Λ hΛ
  obtain ⟨U,hU,C,hC,H⟩ := RiiOwnerC.regionIIExistence_proof n hn c hc hcn Λ hΛ
  refine ⟨U,hU,C,hC,?_⟩
  intro uin huin
  obtain ⟨Ω,r,φ,ΩV,rV,φV,h⟩ := H uin huin
  exact ⟨Ω,r,φ,ΩV,rV,φV,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1⟩

end CriticalCollapse.H4Glue
