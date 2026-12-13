module

public import CriticalCollapse.Proofs.Rie278.Integrated

@[expose] public section
namespace CriticalCollapse.Rie278
open Set MeasureTheory CentreExt GarfExact LocRi191 Ri211 DoubleNull

/-- Graph node P:main-proposition-region-i#integrated-energy-estimate-I
(arXiv v1 L.1152–1155): the integrated inequality with the frozen Garfinkle
scalar in the literal difference field. The landed source-error formulas
use the equivalent positive-root Garfinkle expression, whose equality
and within-domain derivative equality are proved, rather than assumed. -/
theorem integratedEnergyEstimateI_frozen {D : Set (ℝ × ℝ)} {u v Λ c : ℝ}
    (huv : u ≤ v) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hD0 : D ⊆ garfinkleDomain) (hsub : centreTriangle u v ⊆ D) :
    let f := fun q => φ q-garfinklePhi c q
    (∫ s in u..v, (partialU D f (s,v))^2) +
      (∫ t in u..v, (partialV D f (u,t))^2) ≤
        ∫ s in u..v, ∫ t in s..v,
          (|riaErrorI D r f (s,t)|+|riaErrorII D r f c (s,t)|) := by
  intro f
  let g := fun q => φ q-phi c q
  have he : EqOn f g D := by
    intro p hp
    dsimp only [f,g]
    rw [GarfProv.phi_eq c (hD0 hp)]
  have hU : EqOn (partialU D f) (partialU D g) D := fun _ hp => partialU_congr he hp
  have hV : EqOn (partialV D f) (partialV D g) D := fun _ hp => partialV_congr he hp
  have hleft : (∫ s in u..v, (partialU D f (s,v))^2) +
      (∫ t in u..v, (partialV D f (u,t))^2) =
      (∫ s in u..v, (partialU D g (s,v))^2) +
        (∫ t in u..v, (partialV D g (u,t))^2) := by
    congr 1
    · apply intervalIntegral.integral_congr
      intro s hsI
      rw [uIcc_of_le huv] at hsI
      change (partialU D f (s,v))^2 = (partialU D g (s,v))^2
      rw [hU (hsub ⟨hsI.1,hsI.2,le_rfl⟩)]
    · apply intervalIntegral.integral_congr
      intro t htI
      rw [uIcc_of_le huv] at htI
      change (partialV D f (u,t))^2 = (partialV D g (u,t))^2
      rw [hV (hsub ⟨le_rfl,htI.1,htI.2⟩)]
  have herr : ∀ p ∈ D,
      |riaErrorI D r f p|+|riaErrorII D r f c p| =
        |riaErrorI D r g p|+|riaErrorII D r g c p| := by
    intro p hp
    simp only [riaErrorI,riaErrorII,hU hp,hV hp]
  have hright : (∫ s in u..v, ∫ t in s..v,
      (|riaErrorI D r f (s,t)|+|riaErrorII D r f c (s,t)|)) =
      ∫ s in u..v, ∫ t in s..v,
        (|riaErrorI D r g (s,t)|+|riaErrorII D r g c (s,t)|) := by
    apply intervalIntegral.integral_congr
    intro s hsI
    rw [uIcc_of_le huv] at hsI
    apply intervalIntegral.integral_congr
    intro t htI
    rw [uIcc_of_le hsI.2] at htI
    exact herr (s,t) (hsub ⟨hsI.1,htI.1,htI.2⟩)
  rw [hleft,hright]
  exact integratedEnergyEstimateI huv hs hdata hD0 hsub

/-- Graph node P:main-proposition-region-i#integrated-energy-estimate-I
(arXiv v1 L.1152–1155): the exact source inequality on the full closed
general-K Region I, using the frozen Garfinkle scalar. The pointwise
triangle and background-domain inclusions require only K>0. -/
theorem regionI_integratedEnergyEstimateI_frozen {Λ c K uIn : ℝ} (hK : 0 < K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hdata : HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ) :
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-garfinklePhi c q
    ∀ p ∈ D,
      (∫ s in p.1..p.2, (partialU D f (s,p.2))^2) +
        (∫ t in p.1..p.2, (partialV D f (p.1,t))^2) ≤
          ∫ s in p.1..p.2, ∫ t in s..p.2,
            (|riaErrorI D r f (s,t)|+|riaErrorII D r f c (s,t)|) := by
  intro D f p hp
  have hD0 : D ⊆ garfinkleDomain := by
    intro q hq
    exact ⟨hq.2.2.1,hq.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq.2.1.ne) _)))⟩
  exact integratedEnergyEstimateI_frozen hp.2.2.1 hs hdata hD0
    (riaEs_region_triangle (sq_nonneg c) hK hp)

end CriticalCollapse.Rie278
