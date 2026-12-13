module

public import CriticalCollapse.Proofs.Ria279.FifthRoot
public import CriticalCollapse.Proofs.Ria279.FifthWeightedAlgebra
public import CriticalCollapse.Proofs.Rij276.WeightedWave

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E, Step 2.4b (C2PHI-I L224–242): the actual
weighted scalar has the source r^(3/2) mixed-derivative majorant with
C_G=7*C0+8*|Lambda| *C0^2. This intermediate consumes only source H-Omega,
regularity and scalar two-jets; E0, E1 and E2a are proved internally. -/
theorem c2phiE_weightedBound_of_inputs {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ G)
    (hjets : ∀ t, (t,t) ∈ G →
      partialU G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (partialU G (fun q => φ q-phi c q)) (t,t) = 0 ∧
      partialV G (partialV G (fun q => φ q-phi c q)) (t,t) = 0)
    (hΩ : ∀ p ∈ G, Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    ∀ p ∈ G, p.1 < p.2 →
      |partialU G (partialV G (weightedScalar r φ c)) p| ≤
        (7*C+8*|Λ| *C^2)*r p*Real.sqrt (r p)*
          (|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hD0 : G ⊆ D0 := hregion.trans (regionK_subset_D0 hK)
  have hGeo := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  have hF := c2phiE_forcing hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  have hf := c2phiE_cubicScalar_of_inputs hΛ hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr hφ3 hjets
  intro p hpG hlt
  have hR : 0 < r p := lt_of_le_of_ne (hdata.1 p hpG).1
    (fun he => hlt.ne ((hdata.1 p hpG).2.mp he.symm))
  have hΩ0 := (hs.2.2.2.2.2.1 p hpG).le
  have hru : |partialU G r p| ≤ 3/4 := abs_le.mpr
    ⟨by linarith only [(hGeo p hpG).2.2.2.1],by linarith only [(hGeo p hpG).2.2.1]⟩
  have hrv : |partialV G r p| ≤ 3/4 := abs_le.mpr
    ⟨by linarith only [(hGeo p hpG).1],(hGeo p hpG).2.1⟩
  have hcut := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall (hregion hpG)
  have hGeoP := hGeo p hpG
  have hu : p.1 < 0 := (hD0 hpG).1.trans_lt (hD0 hpG).2
  have hRU : r p ≤ |p.1| := by rw [abs_of_neg hu]; linarith only [hGeoP.2.2.2.2.2,hu,(hD0 hpG).2]
  have hX : 0 ≤ (|p.1|/|p.2|)^(c^2) := by positivity
  have hsq := pow_le_pow_left₀ hR.le hRU 2
  have hsm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC0) hX
  have hsm1 := mul_le_mul_of_nonneg_right hC (show 0 ≤ (r p)^2*(|p.1|/|p.2|)^(c^2) by positivity)
  have hsmallR : (r p)^2*(|p.1|/|p.2|)^(c^2) ≤ 1 := by nlinarith only [hcut,hsm,hsm1]
  have hFp : |scalarForcing G r c p| ≤
      4*C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
    nlinarith only [hF p hpG]
  exact c2phiE_weighted_algebra hR (Real.sqrt_pos.mpr hR) (Real.sq_sqrt hR.le)
    hC0 (by positivity) hX hΩ0 (hΩ p hpG) hsmallR hFp (hf p hpG) hru hrv
    (rr63aC1_weightedWave hs hD0 hpG hlt hR)

end CriticalCollapse.Ria279
