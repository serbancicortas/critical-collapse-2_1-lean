module

public import CriticalCollapse.Proofs.Ria279.C3LapsePrimitiveSix
public import CriticalCollapse.Proofs.Ria279.LapseIntegralFive
public import CriticalCollapse.Proofs.Ria279.C3LapseSourceIdentityFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3LAPSE, source regularity step for B25
(RI-GAPS-B L347–351): the literal second log-lapse jet is C1 on
every contained closed nondegenerate centre triangle, under only source
C2 lapse/C3 scalar regularity and the already proved identity 2.2.1. -/
theorem ribC3lapse_secondJet_C1_triangle6 {Λ c K C uIn : ℝ}
    (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧ φ (t,t) = phiCenterLog c t)
    (hrr : ∀ p ∈ regionK (c^2) K uIn, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn)) :
    let D := regionK (c^2) K uIn
    ∀ a b : ℝ, a < b → centreTriangle a b ⊆ D →
      ContDiffOn ℝ 1 (partialV D (partialV D (logLapseError Ω c))) (centreTriangle a b) := by
  intro D a b hab hsub
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hID := ribLapse2_integral_source5 hK hC huIn hP1 hs hΓ hrr hφ3
  let Q := partialV D (partialU D (partialV D (logLapseError Ω c)))
  have hQ : ContDiffOn ℝ 1 Q D := contDiffOn_partialV (n := 1)
    (ribC3lapse_waveSourceRegularity (c := c) hs hD0 hφ3) hs.2.1
  have hstar : ∀ p ∈ centreTriangle a b, ∀ t ∈ Icc (0:ℝ) 1,
      (p.2-(p.2-p.1)*t,p.2) ∈ centreTriangle a b := by
    intro p hp t ht
    have hg : 0 ≤ p.2-p.1 := sub_nonneg.mpr hp.2.1
    have h1 := mul_nonneg hg (sub_nonneg.mpr ht.2)
    have h2 := mul_nonneg hg ht.1
    exact ⟨by nlinarith only [hp.1,h1],by nlinarith only [h2],hp.2.2⟩
  have hprim := ribC3lapse_primitive_C1_6 (uniqueDiffOn_centreTriangle hab)
    (riaIe_triangle_compact a b) (convex_centreTriangle a b) hstar (hQ.mono hsub)
  have hres : ContDiffOn ℝ 1 (fun p => -Λ/2-∫ s in p.1..p.2, Q (s,p.2)) (centreTriangle a b) :=
    contDiffOn_const.sub hprim
  exact hres.congr (fun p hp => hID p (hsub hp))

end CriticalCollapse.Ria279
