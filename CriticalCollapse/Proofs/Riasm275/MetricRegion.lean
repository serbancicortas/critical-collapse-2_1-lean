module

public import CriticalCollapse.Proofs.Riasm275.MetricCurvature
public import CriticalCollapse.Proofs.Riasm275.Trace

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Riabc272 Ri211 CentreExt

/-- Graph node RIA-SG, metric bridge (RI-GAPS-A L19-L31,L329): Region I
is accumulated by its interior, including all its boundary edges. -/
theorem region_subset_closure_interior {d K uIn : ℝ} (hd : 0 ≤ d)
    (hK : 0 < K) (huIn : uIn < 0) (hP1 : K*|uIn|^(d+1) < 1) :
    regionK d K uIn ⊆ closure (interior (regionK d K uIn)) := by
  intro p hp
  obtain ⟨a,b,hab,hpT,hTR⟩ := riaBc_region_triangle_cover hd hK huIn hP1 p hp
  exact closure_mono (interior_mono hTR) (mem_closure_interior_centreTriangle hab hpT)

/-- Graph node RIA-SG, metric bridge (RI-GAPS-A L19-L31,L329): every
Region I point, including its centre, is a limit of noncentral Region I points. -/
theorem region_subset_closure_offCentre {d K uIn : ℝ} (hd : 0 ≤ d)
    (hK : 0 < K) (huIn : uIn < 0) (hP1 : K*|uIn|^(d+1) < 1) :
    regionK d K uIn ⊆ closure {q : ℝ × ℝ | q ∈ regionK d K uIn ∧ q.1 < q.2} := by
  intro p hp
  obtain ⟨a,b,hab,hpT,hTR⟩ := riaBc_region_triangle_cover hd hK huIn hP1 p hp
  let f : ℝ → ℝ × ℝ := fun t => (1-t) • p + t • (a,b)
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa only [f, sub_zero, one_smul, zero_smul, add_zero] using (hfc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply mem_closure_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hft : f t ∈ centreTriangle a b :=
    (convex_centreTriangle a b) hpT ⟨le_rfl,hab.le,le_rfl⟩
      (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  refine ⟨hTR hft,?_⟩
  have hm := mul_pos ht.1 (sub_pos.mpr hab)
  have hn := mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hpT.2.1)
  dsimp [f]
  change (1-t)*p.1+t*a < (1-t)*p.2+t*b
  nlinarith

/-- Graph node RIA-SG, metric bridge (arXiv v1 L.810-828): the scalar
curvature of the nondegenerate polar metric is the traced source expression
on the entire noncentral Region I, including one-sided edge values. -/
theorem scalar_eq_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ regionK (c^2) K uIn) (hoff : p.1 < p.2) :
    scalarCurvature (regionK (c^2) K uIn) Ω r p =
      doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ p :=
  scalar_eq_doubleNull hs (region_subset_closure_interior (sq_nonneg c) hK huIn
    (riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut)) hp (hpos p hp hoff).ne'

/-- RI-GAPS-A L329: the continuous completion of the metric's polar
scalar curvature to the collapsed circular orbits. It is defined using only
the metric and the domain, independently of Lambda and the scalar field.
Identification with a scalar computed in a regular spacetime chart at the
centre still requires the regular-centre geometric bridge. -/
noncomputable def polarScalarLimit (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  limUnder (𝓝[{q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}] p) (scalarCurvature D Ω r)

/-- Graph node RIA-SG, metric bridge (RI-GAPS-A L329): the metric-only
polar scalar limit exists at every Region I point and equals the source
traced expression, including at the centre. -/
theorem polarScalarLimit_eq {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ regionK (c^2) K uIn) :
    polarScalarLimit (regionK (c^2) K uIn) Ω r p =
      doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ p := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hcl := region_subset_closure_offCentre (sq_nonneg c) hK huIn hP1 hp
  have : NeBot (𝓝[{q : ℝ × ℝ | q ∈ regionK (c^2) K uIn ∧ q.1 < q.2}] p) :=
    mem_closure_iff_clusterPt.mp hcl
  apply Tendsto.limUnder_eq
  have ht := ((riaSg_curvature_continuous hs) p hp).mono
    (show {q : ℝ × ℝ | q ∈ regionK (c^2) K uIn ∧ q.1 < q.2} ⊆
      regionK (c^2) K uIn from fun q hq => hq.1)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (scalar_eq_region hΛ hc hc1 hK huIn hcut hs hpos hq.1 hq.2).symm

/-- Graph node RIA-SG, metric bridge (RI-GAPS-A L329): any continuous
geometric scalar agreeing with the metric contraction off the centre is
uniquely determined on the full domain. This lemma does not assume the
existence of a regular spacetime chart. -/
theorem continuous_scalar_unique {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ F : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hF : ContinuousOn F (regionK (c^2) K uIn))
    (hagree : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 →
      F p = scalarCurvature (regionK (c^2) K uIn) Ω r p) :
    EqOn F (doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ)
      (regionK (c^2) K uIn) := by
  have he : EqOn F (doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ)
      {p : ℝ × ℝ | p ∈ regionK (c^2) K uIn ∧ p.1 < p.2} := by
    intro p hp
    exact (hagree p hp.1 hp.2).trans
      (scalar_eq_region hΛ hc hc1 hK huIn hcut hs hpos hp.1 hp.2)
  exact he.of_subset_closure hF (riaSg_curvature_continuous hs) (fun p hp => hp.1)
    (region_subset_closure_offCentre (sq_nonneg c) hK huIn
      (riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut))

end CriticalCollapse.Riasm275.MetricBridge
