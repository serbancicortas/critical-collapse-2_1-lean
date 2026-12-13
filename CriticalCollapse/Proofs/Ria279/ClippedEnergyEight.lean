module

public import CriticalCollapse.Proofs.Ria279.ClippedEnergySourceSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L157):
the literal absolute energy source bound on every closed clipped domain,
for any uniform source coefficient C and any majorizing coefficient Q.
The endpoint cases vanish, without additional regularity hypotheses. -/
theorem r63b3srcClipped_energy8 {G : Set (ℝ × ℝ)} {Λ c C Q u v seam K δ : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hseam : u ≤ seam)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hC : 1 ≤ C) (hQ : 0 ≤ Q)
    (hδ : 0 ≤ δ) (hK : 0 < K)
    (hsmall : C*|u|^2*(|u|/|v|)^(c^2) ≤ 1/64)
    (hI : 16*C*K^(-(c^2)) ≤ Q) (hII : 48*C ≤ Q) (hL : 8*C ≤ Q)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ) (hD0 : G ⊆ D0)
    (hT : clippedDelta7 u v seam ⊆ G)
    (hp : ∀ p ∈ clippedDelta7 u v seam,
      |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ clippedDelta7 u v seam, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hA1 : ∀ q ∈ clippedDelta7 u v seam,
      clippedEnergy7 G (fun p => φ p-phi c p) q.1 q.2 seam ≤ r q*|q.1|^δ)
    (hboundary : K*|u|^(c^2+2) ≤ |v|) :
    let f := fun q => φ q-phi c q
    (∫ s in u..min v seam, ∫ t in s..v, (|riaErrorI G r f (s,t)|+|riaErrorII G r f c (s,t)|)) ≤
      Q*(r (u,v)*|u|^(δ+2-alphaC c)+(r (u,v))^2*|u|^(δ/2)*(|u|/|v|)^(c^2-1/2)+
        r (u,v)*|u|^(1+δ/2)*Real.sqrt (Real.log (|u|/|v|))) := by
  intro f
  have hr : 0 ≤ r (u,v) := (hdata.1 _ (hT ⟨le_rfl,le_min huv hseam,le_rfl⟩)).1
  by_cases he : u = v
  · have hcut : min v seam = u := by rw [← he,min_eq_left hseam]
    rw [hcut,intervalIntegral.integral_same]
    positivity
  by_cases heS : u = seam
  · have hcut : min v seam = u := by rw [← heS,min_eq_right huv]
    rw [hcut,intervalIntegral.integral_same]
    positivity
  have hb := r63b3srcClipped_energySource7 (lt_of_le_of_ne huv he) hv (lt_of_le_of_ne hseam heS)
    hc hc1 hC hδ hK hsmall hs hdata hD0 hT hp hq hrr hA1 hboundary
  have hmI := mul_le_mul_of_nonneg_right hI
    (show 0 ≤ r (u,v)*|u|^(δ+2-alphaC c) by positivity)
  have hmII := mul_le_mul_of_nonneg_right hII
    (show 0 ≤ (r (u,v))^2*|u|^(δ/2)*(|u|/|v|)^(c^2-1/2) by positivity)
  have hmL := mul_le_mul_of_nonneg_right hL
    (show 0 ≤ r (u,v)*|u|^(1+δ/2)*Real.sqrt (Real.log (|u|/|v|)) by positivity)
  nlinarith only [hb,hmI,hmII,hmL]

end CriticalCollapse.Ria279
