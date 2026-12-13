module

public import CriticalCollapse.Proofs.Riasm275.Curvature
public import CriticalCollapse.Proofs.Riasm275.Trace

@[expose] public section
namespace CriticalCollapse.Riasm275
open Set Filter Topology Riabc272 Ri211
open scoped ContDiff

/-- Graph node RIA-SM: the same source fields solve
all five frozen equations at every finite classical order, without a new
smallness threshold. This exposes the all-orders solution class to consumers. -/
theorem riaSm_allOrders {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionK (c^2) K uIn) Ω r φ := by
  intro k hk
  obtain ⟨hΩ,hr,hφ⟩ := riaSm_finite hk hΛ hc hc1 hK huIn hcut hs hpos hcentre
  exact ⟨hk,hs.2.1,hΩ,hr,hφ,hs.2.2.2.2.2⟩

/-- Graph node RIA-SM, existence
form: the RIA-BC solution exists with the full centre data and is smooth
on Region I at the original source threshold, independent of order. -/
theorem riaSm_exists {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ ∧
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ ∧
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) ∧
      ContDiffOn ℝ ∞ Ω (regionK (c^2) K uIn) ∧
      ContDiffOn ℝ ∞ r (regionK (c^2) K uIn) ∧
      ContDiffOn ℝ ∞ φ (regionK (c^2) K uIn) := by
  obtain ⟨Ω,r,φ,hs,hpos,hcentre,_⟩ := riaBc_exists_unique hΛ hc hc1 hK huIn hcut
  exact ⟨Ω,r,φ,hs,riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre,
    hpos,riaSm hΛ hc hc1 hK huIn hcut hs hpos hcentre⟩

/-- Graph node RIA-SG: source-ordered S1–S3.
The centre trace diverges with the sign of c and in absolute value for
either sign; no continuous extension can contain b_Gamma; the on-shell
scalar curvature is continuous on Region I, equals 6 Lambda - c²/t² on
Gamma, and tends to negative infinity there. No WCC2 first-singularity
claim is made, in accordance with the node contract. -/
theorem riaSg {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    (∀ t ∈ Ico uIn 0, φ (t,t) = -c*Real.log (-t)) ∧
    (0 < c → Tendsto (fun t => φ (t,t)) (𝓝[<] (0 : ℝ)) atTop) ∧
    (c < 0 → Tendsto (fun t => φ (t,t)) (𝓝[<] (0 : ℝ)) atBot) ∧
    Tendsto (fun t => |φ (t,t)|) (𝓝[<] (0 : ℝ)) atTop ∧
    (∀ S : Set (ℝ × ℝ), regionK (c^2) K uIn ⊆ S → (0,0) ∈ S →
      ¬ ∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧ EqOn F φ (regionK (c^2) K uIn)) ∧
    ContinuousOn (doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ)
      (regionK (c^2) K uIn) ∧
    (∀ t ∈ Ico uIn 0,
      doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ (t,t) = 6*Λ-c^2/t^2) ∧
    Tendsto (fun t => doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ (t,t))
      (𝓝[<] (0 : ℝ)) atBot := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hcnz : c ≠ 0 := by intro he; rw [he] at hc; norm_num at hc
  have hmem {t : ℝ} (ht : t ∈ Ico uIn 0) :=
    riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have htrace (t : ℝ) (ht : t ∈ Ico uIn 0) : φ (t,t) = phiCenterLog c t :=
    (hcentre t (hmem ht)).2.2.2
  have hevent : (fun t => φ (t,t)) =ᶠ[𝓝[<] (0 : ℝ)] phiCenterLog c := by
    filter_upwards [Ioo_mem_nhdsLT huIn] with t ht
    exact htrace t ⟨ht.1.le,ht.2⟩
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hcurv (t : ℝ) (ht : t ∈ Ico uIn 0) :
      doubleNullScalarCurvature Λ (regionK (c^2) K uIn) Ω φ (t,t) = 6*Λ-c^2/t^2 :=
    riaSg_curvature_centre hdata ht.2 (hmem ht)
  refine ⟨fun t ht => htrace t ht,
    fun h => (riaSg_log_pos h).congr' hevent.symm,
    fun h => (riaSg_log_neg h).congr' hevent.symm,
    (riaSg_log_abs hcnz).congr' (hevent.fun_comp abs).symm,
    riaSg_noContinuousExtension (sq_nonneg c) hK huIn hP1 hcnz htrace,
    riaSg_curvature_continuous hs,hcurv,?_⟩
  apply (riaSg_curvature_limit (Λ := Λ) hcnz).congr'
  filter_upwards [Ioo_mem_nhdsLT huIn] with t ht
  exact (hcurv t ⟨ht.1.le,ht.2⟩).symm

end CriticalCollapse.Riasm275
