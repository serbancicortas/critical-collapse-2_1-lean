module

public import CriticalCollapse.Proofs.Ria279.C3LapseCutRegularSix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3LAPSE, B25 regularity (RI-GAPS-B L347–351):
reconstruct C2 regularity of the first outgoing log-lapse jet from its
C1 incoming and outgoing derivatives, under only source regularity. -/
theorem ribC3lapse_firstJet_C2_source6 {Λ c K C uIn : ℝ}
    (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧ φ (t,t) = phiCenterLog c t)
    (hrr : ∀ p ∈ regionK (c^2) K uIn, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn)) :
    ContDiffOn ℝ 2 (partialV (regionK (c^2) K uIn) (logLapseError Ω c))
      (regionK (c^2) K uIn) := by
  let D := regionK (c^2) K uIn
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hlog := ribLapse2_logRegularity (c := c) hs hD0
  have hL1 := contDiffOn_partialV (n := 1) hlog hs.2.1
  have hU1 : ContDiffOn ℝ 1 (partialU D (partialV D (logLapseError Ω c))) D :=
    (ribC3lapse_waveSourceRegularity (c := c) hs hD0 hφ3).of_le (by norm_num)
  have hV1 := ribC3lapse_secondJet_C1_source6 hK hC huIn hP1 hs hΓ hrr hφ3
  have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ (partialV D (logLapseError Ω c)) D) D := by
    have h := (hU1.smul (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      (hV1.smul (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))
    exact h.congr (fun q _ => Calc.fderivWithin_eq_partials D _ q)
  exact contDiffOn_succ_of_fderivWithin (hL1.differentiableOn (by norm_num)) (by norm_num) hfd

end CriticalCollapse.Ria279
