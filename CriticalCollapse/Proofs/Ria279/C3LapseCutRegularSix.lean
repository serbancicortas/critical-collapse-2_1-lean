module

public import CriticalCollapse.Proofs.Ria279.C3LapseTriangleRegularSix
public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node RIB-C3LAPSE, integral differentiation (RI-GAPS-B L347–351):
compact source cuts give C1 regularity of the incoming primitive on the
entire original domain, including each boundary edge. -/
theorem ribC3lapse_primitive_region_C1_6 {c K uIn : ℝ}
    (hK : 0 < K) (huIn : uIn < 0) (hP1 : K*|uIn|^(c^2+1) < 1)
    {Q : ℝ × ℝ → ℝ} (hQ : ContDiffOn ℝ 1 Q (regionK (c^2) K uIn)) :
    ContDiffOn ℝ 1 (fun p => ∫ s in p.1..p.2, Q (s,p.2)) (regionK (c^2) K uIn) := by
  let D := regionK (c^2) K uIn
  intro p hp
  obtain ⟨s,hs,hps,hpE⟩ := riaBc_cut_exhausts hK huIn hp
  let E := regionCut (c^2) K uIn s
  let O : Set (ℝ × ℝ) := {q | q.2 < s}
  have ho : IsOpen O := isOpen_lt continuous_snd continuous_const
  have hconv : Convex ℝ E :=
    (Riasm275.MetricBridge.convex_region (sq_nonneg c) hK.le).inter
      ((convex_Iic s).linear_preimage (ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap)
  have hpcl : p ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hpT,hTR⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 p hp
    exact closure_mono (interior_mono hTR) (mem_closure_interior_centreTriangle hab hpT)
  obtain ⟨q,hqO,hqD⟩ := mem_closure_iff_nhds.1 hpcl O (ho.mem_nhds hps)
  have hqi : q ∈ interior E := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset ((isOpen_interior.inter ho).mem_nhds ⟨hqD,hqO⟩)
    intro z hz
    exact ⟨interior_subset hz.1,(show z.2 < s from hz.2).le⟩
  have hstar : ∀ z ∈ E, ∀ t ∈ Icc (0:ℝ) 1,
      (z.2-(z.2-z.1)*t,z.2) ∈ E := by
    intro z hz t ht
    have hg : 0 ≤ z.2-z.1 := sub_nonneg.mpr hz.1.2.2.1
    have h1 := mul_nonneg hg (sub_nonneg.mpr ht.2)
    have h2 := mul_nonneg hg ht.1
    exact ⟨riaEs_region_triangle (sq_nonneg c) hK hz.1
      ⟨by nlinarith only [h1],by nlinarith only [h2],le_rfl⟩,hz.2⟩
  have hprim := ribC3lapse_primitive_C1_6 (uniqueDiffOn_convex hconv ⟨q,hqi⟩)
    (riaBc_cut_compact (sq_nonneg c) hs.2) hconv hstar (hQ.mono inter_subset_left)
  have hsub : D ∩ O ⊆ E := fun z hz => ⟨hz.1,(show z.2 < s from hz.2).le⟩
  have heq : D ∩ O =ᶠ[𝓝 p] D := by
    filter_upwards [ho.mem_nhds hps] with z hz
    exact propext ⟨fun h => h.1,fun h => ⟨h,hz⟩⟩
  exact ((hprim.mono hsub) p ⟨hp,hps⟩).congr_set heq

/-- Graph node RIB-C3LAPSE, B25 regularity (RI-GAPS-B L347–351):
the literal second log-lapse jet is C1 on all of D under source regularity. -/
theorem ribC3lapse_secondJet_C1_source6 {Λ c K C uIn : ℝ}
    (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧ φ (t,t) = phiCenterLog c t)
    (hrr : ∀ p ∈ regionK (c^2) K uIn, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn)) :
    ContDiffOn ℝ 1 (partialV (regionK (c^2) K uIn)
      (partialV (regionK (c^2) K uIn) (logLapseError Ω c))) (regionK (c^2) K uIn) := by
  let D := regionK (c^2) K uIn
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hID := ribLapse2_integral_source5 hK hC huIn hP1 hs hΓ hrr hφ3
  let Q := partialV D (partialU D (partialV D (logLapseError Ω c)))
  have hQ : ContDiffOn ℝ 1 Q D := contDiffOn_partialV (n := 1)
    (ribC3lapse_waveSourceRegularity (c := c) hs hD0 hφ3) hs.2.1
  have hprim := ribC3lapse_primitive_region_C1_6 hK huIn hP1 hQ
  have hres : ContDiffOn ℝ 1 (fun p => -Λ/2-∫ s in p.1..p.2, Q (s,p.2)) D :=
    contDiffOn_const.sub hprim
  exact hres.congr (fun p hp => hID p hp)

end CriticalCollapse.Ria279
