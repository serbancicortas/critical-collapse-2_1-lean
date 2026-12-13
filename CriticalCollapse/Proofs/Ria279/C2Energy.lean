module

public import CriticalCollapse.Proofs.Ria279.FifthClauses
public import CriticalCollapse.Proofs.Ria279.P1Jets

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E (C2PHI-I L67–106,L111–275): all source
L0/E0/E1/E2/E3 conclusions, including Gamma, with only the node's
source hypotheses. The genuine energy supremum is proved finite and
absorbed; all scalar jet inputs are discharged by the P1 centre argument.
The explicit coefficient depends only on |Lambda| and C0. -/
theorem c2phiE {Λ c K uIn C : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hdata : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let f := fun q => φ q-phi c q
    ∀ p ∈ (regionK (c^2) K uIn),
      (1/4 ≤ partialV (regionK (c^2) K uIn) r p ∧ partialV (regionK (c^2) K uIn) r p ≤ 3/4 ∧
        1/4 ≤ -partialU (regionK (c^2) K uIn) r p ∧ -partialU (regionK (c^2) K uIn) r p ≤ 3/4 ∧
        (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
        2*r p/3 ≤ radius p ∧ radius p ≤ 2*r p) ∧
      |scalarForcing (regionK (c^2) K uIn) r c p| ≤ 4*C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      energy (regionK (c^2) K uIn) f p ≤ 256*C^2*(r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 ∧
      |f p| ≤ T*min ((r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialU (regionK (c^2) K uIn) f p| ≤ T*min ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        (r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialV (regionK (c^2) K uIn) f p| ≤ T*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialU (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) f) p| ≤ T*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
  obtain ⟨hjets,hjetUV⟩ := regionI_scalarJets_of_p1 hK huIn hP1 hs hdata
  exact c2phiE_of_inputs hΛ hc hc1 hK huIn hC hsmall hs hdata
    (Subset.rfl : regionK (c^2) K uIn ⊆ regionK (c^2) K uIn)
    (fun p hpG => riaEs_region_triangle (sq_nonneg c) hK hpG)
    hp hq hrr hφ3 hjets hΩ hjetUV

end CriticalCollapse.Ria279
