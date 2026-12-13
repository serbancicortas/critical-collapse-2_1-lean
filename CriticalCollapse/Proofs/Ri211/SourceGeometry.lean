module

public import CriticalCollapse.Proofs.Ri211.EnergyStepZero
public import CriticalCollapse.Proofs.Ri211.Region

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- Graph node RIA-ES: the whole geometric
Step 0 on a source b-past set, directly from its H-r hypotheses and the exact
initial-time epsilon_K smallness. Triangle closure is the source b-past property
inside {u_in<=u<=v<0}; no bootstrap estimate on the scalar energy is assumed. -/
theorem riaEs_source_geometry {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) :
    ∀ p ∈ G,
      1/4 ≤ partialV G r p ∧ partialV G r p ≤ 3/4 ∧
      1/4 ≤ -partialU G r p ∧ -partialU G r p ≤ 3/4 ∧
      (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 := by
  have hd : 0 ≤ c^2 := by linarith only [hc]
  have hC0 : 0 ≤ C := by linarith only [hC]
  intro p hpG
  have hpR := hregion hpG
  have hv : p.2 < 0 := hpR.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hpR.2.1.ne) _)))
  have hsmallp := riaEs_region_small hd hc1 hK hC0 huIn hsmall hpR
  have hQ := hpast p hpG
  exact riaEs_stepZero hpR.2.2.1 hv hC0 hd hsmallp hs hdata hQ
    (fun q hq' => hp q (hQ hq')) (fun q hq' => hq q (hQ hq'))
    (fun q hq' => hrr q (hQ hq')) p ⟨le_rfl,hpR.2.2.1,le_rfl⟩

end CriticalCollapse.Ri211
