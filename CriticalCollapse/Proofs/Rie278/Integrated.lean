module

public import CriticalCollapse.Proofs.LocRi191.Integrated
public import CriticalCollapse.Proofs.Ri211.Region

@[expose] public section
namespace CriticalCollapse.Rie278
open Set MeasureTheory CentreExt GarfExact LocRi191 Ri211

/-- Graph node P:main-proposition-region-i#integrated-energy-estimate-I
(arXiv v1 L.1152–1155; RIA-IE): the two scalar-difference fluxes are
bounded by the triangle integral of the absolute source errors. The fluxes
are in the manuscript's order. The ambient domain contains the whole centre
triangle; all derivatives are within that same domain. No integrability or
pointwise error estimate is assumed. -/
theorem integratedEnergyEstimateI {D : Set (ℝ × ℝ)} {u v Λ c : ℝ}
    (huv : u ≤ v) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ D0) (hsub : centreTriangle u v ⊆ D) :
    let f := fun q => φ q-phi c q
    (∫ s in u..v, (partialU D f (s,v))^2) +
      (∫ t in u..v, (partialV D f (u,t))^2) ≤
        ∫ s in u..v, ∫ t in s..v,
          (|riaErrorI D r f (s,t)|+|riaErrorII D r f c (s,t)|) := by
  simpa only [add_comm] using (riaIe_root huv hs hdata hD0 hsub).1

/-- Graph node P:main-proposition-region-i#integrated-energy-estimate-I
(arXiv v1 L.1152–1155; RI-GAPS-A L19,L189–198): the integrated inequality
at every point of the general-K Region I, including Gamma and the initial
edge. Triangle containment and the Garfinkle domain inclusion are proved
from the source region definition. There are no constants to choose. -/
theorem regionI_integratedEnergyEstimateI {Λ c K uIn : ℝ} (hK : 0 < K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hdata : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ) :
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D,
      (∫ s in p.1..p.2, (partialU D f (s,p.2))^2) +
        (∫ t in p.1..p.2, (partialV D f (p.1,t))^2) ≤
          ∫ s in p.1..p.2, ∫ t in s..p.2,
            (|riaErrorI D r f (s,t)|+|riaErrorII D r f c (s,t)|) := by
  intro D f p hp
  have hD0 : D ⊆ D0 := by
    intro q hq
    exact ⟨hq.2.2.1,hq.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq.2.1.ne) _)))⟩
  exact integratedEnergyEstimateI hp.2.2.1 hs hdata hD0
    (riaEs_region_triangle (sq_nonneg c) hK hp)

end CriticalCollapse.Rie278
