module

public import CriticalCollapse.Proofs.Ria279.LapseTriangleIdentityFive
public import CriticalCollapse.Proofs.Ria279.LapseTransportInputs
public import CriticalCollapse.Proofs.Ria279.LapseSecondCentre

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-LAPSE2, exact identity (2.2.1), including Gamma
(RI-GAPS-B L173–179): second outgoing log-lapse error is its constant
centre value minus the integral of the outgoing wave-source derivative.
Only source C2 lapse regularity and C3 scalar regularity are used. -/
theorem ribLapse2_integral_source5 {Λ c K C uIn : ℝ}
    (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hrr : ∀ p ∈ regionK (c^2) K uIn, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn)) :
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, partialV D (partialV D (logLapseError Ω c)) p =
      -Λ/2-∫ s in p.1..p.2, partialV D (partialU D (partialV D (logLapseError Ω c))) (s,p.2) := by
  intro D
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hL := contDiffOn_partialV (n := 1) (ribLapse2_logRegularity (c := c) hs hD0) hs.2.1
  have hQ := ribLapse2_forcingRegularity (c := c) hs hD0 hφ3
  have Z := ribLapse2_centre_source hK hC huIn hP1 hs hΓ hrr
  intro p hp
  have htri : centreTriangle p.1 p.2 ⊆ D := riaEs_region_triangle (sq_nonneg c) hK hp
  have hz := Z p.2 (htri ⟨hp.2.2.1,le_rfl,le_rfl⟩)
  by_cases hdg : p.1 = p.2
  · have eq : p = (p.2,p.2) := Prod.ext hdg rfl
    rw [eq,Z p.2 (eq ▸ hp),intervalIntegral.integral_same,sub_zero]
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp.2.2.1 hdg
    have hid := ribLapse2_triangle_transport_identity hlt hs.2.1 hL hQ htri
      (fun _ _ => rfl) p.2 ⟨hlt.le,le_rfl⟩
    rw [hz] at hid
    change -Λ/2-partialV D (partialV D (logLapseError Ω c)) p = _ at hid
    linarith only [hid]

end CriticalCollapse.Ria279
