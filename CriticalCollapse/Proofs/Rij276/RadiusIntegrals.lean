module

public import CriticalCollapse.Proofs.Rij276.SourceGeometry
public import CriticalCollapse.Proofs.Rij276.Jets
public import CriticalCollapse.Proofs.Rij276.NullMajorants

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Ri211 Riabc272 GarfExact DoubleNull CentreExt LocexRi184

/-- Graph node RR-63A-C1, differentiated radius wave equation in
clause 6.8 (RR-63A-CLOSE L250–255; arXiv v1 L.1207): both pure second
radius derivatives have the displayed transverse transport derivative.
The closure/interior condition is within-domain Schwarz typing, later
discharged for every point of Region I. -/
theorem radiusWave_derivatives {D : Set (ℝ × ℝ)} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hcl : ∀ p ∈ D, p ∈ closure (interior D)) :
    ∀ p ∈ D,
      partialU D (partialV D (partialV D r)) p =
        (Λ/2)*(r p*partialV D Ω p+Ω p*partialV D r p) ∧
      partialV D (partialU D (partialU D r)) p =
        (Λ/2)*(r p*partialU D Ω p+Ω p*partialU D r p) := by
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hru2 := contDiffOn_partialU (n := 2) hr3 hs.2.1
  have hrv2 := contDiffOn_partialV (n := 2) hr3 hs.2.1
  have he : EqOn (partialU D (partialV D r)) (fun q => (Λ/2)*Ω q*r q) D := by
    intro q hq
    linear_combination (hs.2.2.2.2.2.2 q hq).2.1/2
  have hecomm : EqOn (partialV D (partialU D r)) (partialU D (partialV D r)) D :=
    fun q hq => (partialU_partialV_comm hr2 hs.2.1 hq (hcl q hq)).symm
  intro p hp
  have dΩ := hs.2.2.1.differentiableOn (by norm_num) p hp
  have dr := hr3.differentiableOn (by norm_num) p hp
  constructor
  · rw [partialU_partialV_comm hrv2 hs.2.1 hp (hcl p hp),partialV_congr he hp,
      partialV_mul (hs.2.1 p hp) (dΩ.const_mul (Λ/2)) dr,
      GT03.partialV_const_mul (Λ/2) (hs.2.1 p hp) dΩ]
    ring
  · rw [← partialU_partialV_comm hru2 hs.2.1 hp (hcl p hp),
      partialU_congr hecomm hp,partialU_congr he hp,
      partialU_mul (hs.2.1 p hp) (dΩ.const_mul (Λ/2)) dr,
      GT03.partialU_const_mul (Λ/2) (hs.2.1 p hp) dΩ]
    ring

/-- Graph node RR-63A-C1, centre radius input in clause 6.8
(RR-63A-CLOSE L194,L256): the two pure second radius jets vanish at
every centre point of Region I, including u_in. This is the landed
RIA-JET/J0 conclusion on the actual source domain. -/
theorem rr63aC1_radiusSecond_centre {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ t ∈ Ico uIn 0,
      partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r) (t,t) = 0 ∧
      partialU (regionK (c^2) K uIn) (partialU (regionK (c^2) K uIn) r) (t,t) = 0 := by
  intro t ht
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  obtain ⟨b,h,htb,hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1 ht
  have hd (s : ℝ) (hs' : s ∈ Icc t b) : (s,s) ∈ regionK (c^2) K uIn := by
    simpa using htube s hs' 0 ⟨le_rfl,hh.le⟩
  let C := centreOfSolution hs htb hb hh htube
    (fun s hs' => (hcentre s (hd s hs')).1)
    (fun s hs' => (hcentre s (hd s hs')).2.1)
  exact (J0c.rr63Dc2J0_radiusSecond C (s := t) ⟨le_rfl,htb.le⟩).2

/-- Graph node RR-63A-C1, clause 6.8 integral majorants
(RR-63A-CLOSE L250–257; arXiv v1 L.1207–1209): both second pure radius
derivatives are bounded by the exact differentiated-wave null-segment
majorants. All centre jets and domain Schwarz conditions are discharged. -/
theorem rr63aC1_radiusIntegrals {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    ∀ p ∈ D, p.1 < p.2 →
      |partialV D (partialV D r) p| ≤ (|Λ|/2)*∫ s in p.1..p.2,
        (|r (s,p.2)*partialV D Ω (s,p.2)|+|Ω (s,p.2)*partialV D r (s,p.2)|) ∧
      |partialU D (partialU D r) p| ≤ (|Λ|/2)*∫ t in p.1..p.2,
        (|r (p.1,t)*partialU D Ω (p.1,t)|+|Ω (p.1,t)*partialU D r (p.1,t)|) := by
  intro D
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hcl (q : ℝ × ℝ) (hq : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,hT⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hq
    exact (closure_mono (interior_mono hT)) (mem_closure_interior_centreTriangle hab hqT)
  have hder := radiusWave_derivatives hs hcl
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hrv2 := contDiffOn_partialV (n := 2) hr3 hs.2.1
  have hru2 := contDiffOn_partialU (n := 2) hr3 hs.2.1
  have hrvv1 := contDiffOn_partialV (n := 1) hrv2 hs.2.1
  have hruu1 := contDiffOn_partialU (n := 1) hru2 hs.2.1
  have hΩv1 := contDiffOn_partialV (n := 1) hs.2.2.1 hs.2.1
  have hΩu1 := contDiffOn_partialU (n := 1) hs.2.2.1 hs.2.1
  have hrv1 := contDiffOn_partialV (n := 1) hr2 hs.2.1
  have hru1 := contDiffOn_partialU (n := 1) hr2 hs.2.1
  have hMv : ContinuousOn (fun q => (|Λ|/2)*(|r q*partialV D Ω q|+|Ω q*partialV D r q|)) D :=
    ((hr3.continuousOn.mul hΩv1.continuousOn).abs.add
      (hs.2.2.1.continuousOn.mul hrv1.continuousOn).abs).const_mul _
  have hMu : ContinuousOn (fun q => (|Λ|/2)*(|r q*partialU D Ω q|+|Ω q*partialU D r q|)) D :=
    ((hr3.continuousOn.mul hΩu1.continuousOn).abs.add
      (hs.2.2.1.continuousOn.mul hru1.continuousOn).abs).const_mul _
  have hzero := rr63aC1_radiusSecond_centre hΛ hc hc1 hK huIn hcut hs hcentre
  intro p hp hlt
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hsegU (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
  have hsegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := htri ⟨le_rfl,ht.1,ht.2⟩
  have hvb := incoming_null_majorant hlt.le (hrvv1.continuousOn.comp (by fun_prop) hsegU) hsegU
    (fun s ht => hrvv1.differentiableOn one_ne_zero _ (hsegU s ⟨ht.1.le,ht.2.le⟩))
    (fun s ht => by
      rw [(hder _ (hsegU s ⟨ht.1.le,ht.2.le⟩)).1,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
    ((hMv.comp (by fun_prop) hsegU).intervalIntegrable_of_Icc hlt.le)
  have hub := outgoing_null_majorant hlt.le (hruu1.continuousOn.comp (by fun_prop) hsegV) hsegV
    (fun t ht => hruu1.differentiableOn one_ne_zero _ (hsegV t ⟨ht.1.le,ht.2.le⟩))
    (fun t ht => by
      rw [(hder _ (hsegV t ⟨ht.1.le,ht.2.le⟩)).2,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
    ((hMu.comp (by fun_prop) hsegV).intervalIntegrable_of_Icc hlt.le)
  simp only [Function.comp_def] at hvb hub
  have hp2 : p.2 ∈ Ico uIn 0 := ⟨hp.1.trans hlt.le,(regionK_subset_D0 hK hp).2⟩
  rw [(hzero p.2 hp2).1,sub_zero,intervalIntegral.integral_const_mul] at hvb
  rw [(hzero p.1 ⟨hp.1,hp.2.1⟩).2,sub_zero,intervalIntegral.integral_const_mul] at hub
  exact ⟨hvb,hub⟩

end CriticalCollapse.Rij276
