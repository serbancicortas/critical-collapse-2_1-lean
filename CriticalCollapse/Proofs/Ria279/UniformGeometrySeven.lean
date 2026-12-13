module

public import CriticalCollapse.Proofs.Ria279.UniformPreliminarySeven
public import CriticalCollapse.Proofs.Ria279.UniformEnergySeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph node RR-63A-U (RR-63A-CLOSE L48–57,L103–142):
one uniform coefficient and cutoff supply the entire final geometric,
energy and lapse/gamma comparison list on the compact box. -/
theorem rr63aU_geometry7 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ P > 0, ∃ U > 0, ∀ C : ℝ, P ≤ C → ∀ c K uIn : ℝ,
      (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ →
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) →
      (∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
        partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
        φ (t,t) = phiCenterLog c t) →
      let D := regionK (c^2) K uIn
      let f := fun q => φ q-phi c q
      let γ := fun p => Ω p/partialV D r p
      let β := (2-c^2*(c^2+1))/2
      ∀ p ∈ D,
        |γ p-gamma c p| ≤ C*(|p.1|^β*|gamma c p|) ∧
        C⁻¹*|gamma c p| ≤ |γ p| ∧ |γ p| ≤ C*|gamma c p| ∧
        |r p-radius p| ≤ C*(|p.1|^β*|p.2-p.1|) ∧
        C⁻¹*(|p.1|-|p.2|) ≤ r p ∧ r p ≤ C*(|p.1|-|p.2|) ∧
        |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2) ∧
        |partialV D r p-1/2| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        |partialU D r p+1/2| ≤ C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
        |r p-radius p| ≤ C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) ∧
        energy D f p ≤ C*(r p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) ∧
        |Real.log (γ p)-Real.log (gamma c p)| ≤ C*|p.1|^(2-c^2*(c^2+1)) ∧
        C⁻¹*(|p.1|/|p.2|)^(c^2) ≤ Ω p ∧ Ω p ≤ C*(|p.1|/|p.2|)^(c^2) ∧
        C⁻¹*(|p.1|/|p.2|)^(c^2) ≤ γ p ∧ γ p ≤ C*(|p.1|/|p.2|)^(c^2)  := by
  obtain ⟨P0,hP0,U0,hU0,H0⟩ := rr63aU_preliminary7 hn hΛ
  obtain ⟨P1,hP1,U1,hU1,H1⟩ := rr63aU_energy7 hn hΛ
  let P := P0+P1
  let U := min U0 U1
  refine ⟨P,add_pos hP0 hP1,U,lt_min hU0 hU1,?_⟩
  intro C hPC c K uIn hparam huIn huCut Ω r φ hs hpos hcentre D f γ β
  have hC0 : P0 ≤ C := (le_add_of_nonneg_right hP1.le).trans hPC
  have hC1 : P1 ≤ C := (le_add_of_nonneg_left hP0.le).trans hPC
  have HU0 := huCut.trans (min_le_left U0 U1)
  have HU1 := huCut.trans (min_le_right U0 U1)
  have HA := H0 C hC0 c K uIn hparam huIn HU0 Ω r φ hs hpos hcentre
  have HB := H1 C hC1 c K uIn hparam huIn HU1 Ω r φ hs hpos hcentre
  intro p hp
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := HA p hp
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,HB p hp⟩

end CriticalCollapse.Ria279
