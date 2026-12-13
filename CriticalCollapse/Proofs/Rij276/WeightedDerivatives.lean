module

public import CriticalCollapse.Proofs.Rij276.WeightedBound
public import CriticalCollapse.Proofs.Rij276.WeightedSegments
public import CriticalCollapse.Proofs.Rij276.IntegratedKernels

@[expose] public section
namespace CriticalCollapse.Rij276
open Set MeasureTheory Ri211 Riabc272 GarfExact DoubleNull CentreExt LocRi191

/-- Graph node RR-63A-C1, clause 6.4 (RR-63A-CLOSE L216–222;
arXiv v1 L.1194 second display): integrate the actual weighted mixed
partials from Gamma against the explicit integrable null majorants.
The outgoing subcritical factor is retained as (1-c²)^(-1), before
applying the parameter-box bound 2n. -/
theorem rr63aC1_weightedDerivatives {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 →
      |partialV (regionK (c^2) K uIn) (weightedScalar r φ c) p| ≤
        2*radiusConstant Λ (c^2)*Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2)*|p.1| +
        8*(Real.sqrt (energyConstant Λ (c^2) K)*(|Λ|+1))*Real.sqrt (r p)*
          |p.1|^((1-c^2)*(3+2*c^2)/2) ∧
      |partialU (regionK (c^2) K uIn) (weightedScalar r φ c) p| ≤
        (2*radiusConstant Λ (c^2)/(1-c^2))*Real.sqrt (r p)*|p.1| +
        8*(Real.sqrt (energyConstant Λ (c^2) K)*(|Λ|+1))*Real.sqrt (r p)*
          |p.1|^((1-c^2)*(3+2*c^2)/2) := by
  let D := regionK (c^2) K uIn
  let f := fun q => φ q-phi c q
  let W := weightedScalar r φ c
  let δ := (1-c^2)*(3+2*c^2)/2
  let A := 2*radiusConstant Λ (c^2)
  let B := Real.sqrt (energyConstant Λ (c^2) K)*(|Λ|+1)
  have hA : 0 ≤ A := by dsimp [A,radiusConstant]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    ((((garfExact_smooth c).2.of_le (by norm_num)) : ContDiffOn ℝ 2 (phi c) D0).mono (regionK_subset_D0 hK))
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hgeom := rr63aC1_source_geometry hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hrad := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hwb := rr63aC1_weightedBound hΛ hc hc1 hK huIn hcut hs hpos hcentre
  intro p hp hlt
  have htri := riaEs_region_triangle (sq_nonneg c) hK hp
  have hv := (regionK_subset_D0 hK hp).2
  have hz := riaIe_source_centre hlt hs hdata (regionK_subset_D0 hK) htri
  have hmon := improveA3_radius_monotonicity hs hΛ.le hlt htri
    (fun q hq => (hdata.1 q (htri hq)).1)
    (fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩)
  have hgap : p.2-p.1 ≤ 4*r p := by linarith only [(hrad p hp).2.2.2.2.1]
  have hR := (hgeom p hp).1
  have hlow (q : ℝ × ℝ) (hq : q ∈ centreTriangle p.1 p.2) :
      (q.2-q.1)/4 ≤ r q := (hrad q (htri hq)).2.2.2.2.1
  have hsegU (s : ℝ) (hs' : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨hs'.1,hs'.2,le_rfl⟩
  have hsegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := htri ⟨le_rfl,ht.1,ht.2⟩
  obtain ⟨hcv,hcu,hzv,hzu⟩ := rr63aC1_weightedSegments hΛ hc hc1 hK huIn hcut hs hpos hcentre p hp
  have hBV (s : ℝ) (ht : s ∈ Ioo p.1 p.2) :
      |partialU D (partialV D W) (s,p.2)| ≤
        A*Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2)+2*B*|p.1|^δ*(p.2-s)^(-(1:ℝ)/2) := by
    have hq : (s,p.2) ∈ centreTriangle p.1 p.2 := ⟨ht.1.le,ht.2.le,le_rfl⟩
    have hqD := htri hq
    have hpow : |s|^δ ≤ |p.1|^δ := Real.rpow_le_rpow (abs_nonneg _) (by
      rw [abs_of_neg hqD.2.1,abs_of_neg hp.2.1]; linarith only [ht.1]) hδ
    have hrat : (|s|/|p.2|)^(c^2) ≤ (|p.1|/|p.2|)^(c^2) :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by
          rw [abs_of_neg hqD.2.1,abs_of_neg hp.2.1]; linarith only [ht.1]) (abs_nonneg _)) (sq_nonneg c)
    have hfirst : A*Real.sqrt (r (s,p.2))*(|s|/|p.2|)^(c^2) ≤
        A*Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2) := by gcongr; exact hmon.2.1 _ hq
    have hinv := inverse_sqrt_radius_bound (sub_pos.mpr ht.2) (hlow _ hq)
    have hsecond : B*|s|^δ/Real.sqrt (r (s,p.2)) ≤ 2*B*|p.1|^δ*(p.2-s)^(-(1:ℝ)/2) := by
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left hpow hB) hinv (by positivity) (by positivity : 0 ≤ B*|p.1|^δ)
      convert hh using 1 <;> ring
    exact (hwb _ hqD ht.2).trans (add_le_add hfirst hsecond)
  have hBU (t : ℝ) (ht : t ∈ Ioo p.1 p.2) :
      |partialV D (partialU D W) (p.1,t)| ≤
        A*Real.sqrt (r p)*(|p.1|/|t|)^(c^2)+2*B*|p.1|^δ*(t-p.1)^(-(1:ℝ)/2) := by
    have hq : (p.1,t) ∈ centreTriangle p.1 p.2 := ⟨le_rfl,ht.1.le,ht.2.le⟩
    have hqD := htri hq
    have hrq := hpos _ hqD ht.1
    have hpi : (p.1,t) ∈ closure (interior D) :=
      (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hlt hq)
    have hcomm := partialUV_comm_withinAt hs.2.1 hqD
      (((hr2 _ hqD).sqrt hrq.ne').mul (hf _ hqD)) hpi
    change partialU D (partialV D W) (p.1,t) = partialV D (partialU D W) (p.1,t) at hcomm
    rw [← hcomm]
    have hfirst : A*Real.sqrt (r (p.1,t))*(|p.1|/|t|)^(c^2) ≤
        A*Real.sqrt (r p)*(|p.1|/|t|)^(c^2) := by gcongr; exact hmon.2.1 _ hq
    have hinv := inverse_sqrt_radius_bound (sub_pos.mpr ht.1) (hlow _ hq)
    have hsecond : B*|p.1|^δ/Real.sqrt (r (p.1,t)) ≤ 2*B*|p.1|^δ*(t-p.1)^(-(1:ℝ)/2) := by
      have hh := mul_le_mul_of_nonneg_left hinv (show 0 ≤ B*|p.1|^δ by positivity)
      convert hh using 1 <;> ring
    exact (hwb _ hqD ht.1).trans (add_le_add hfirst hsecond)
  have hIV := incoming_weighted_kernel_integral hlt.le hv hR hA hB
    (show 0 ≤ |p.1|^δ by positivity) (show 0 ≤ (|p.1|/|p.2|)^(c^2) by positivity) hgap
  have hIU := outgoing_weighted_kernel_integral (d := c^2) hlt.le hv hR hA hB
    (show 0 ≤ |p.1|^δ by positivity) hc1 hgap
  have hdV (s : ℝ) (ht : s ∈ Ioo p.1 p.2) : DifferentiableWithinAt ℝ (partialV D W) D (s,p.2) :=
    (sqrtProduct_partials_differentiable hs.2.1 hr2 hf (hsegU s ⟨ht.1.le,ht.2.le⟩)
      (hpos _ (hsegU s ⟨ht.1.le,ht.2.le⟩) ht.2)).2
  have hdU (t : ℝ) (ht : t ∈ Ioo p.1 p.2) : DifferentiableWithinAt ℝ (partialU D W) D (p.1,t) :=
    (sqrtProduct_partials_differentiable hs.2.1 hr2 hf (hsegV t ⟨ht.1.le,ht.2.le⟩)
      (hpos _ (hsegV t ⟨ht.1.le,ht.2.le⟩) ht.1)).1
  have hvb := incoming_null_majorant hlt.le hcv hsegU hdV hBV hIV.1
  have hub := outgoing_null_majorant hlt.le hcu hsegV hdU hBU hIU.1
  rw [hzv,sub_zero] at hvb
  rw [hzu,sub_zero] at hub
  exact ⟨hvb.trans hIV.2,hub.trans hIU.2⟩

end CriticalCollapse.Rij276
