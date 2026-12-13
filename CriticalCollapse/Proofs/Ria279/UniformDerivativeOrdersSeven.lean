module

public import CriticalCollapse.Proofs.Ria279.C3PhiCommuteSix
public import CriticalCollapse.Proofs.Ria279.LapseCentreFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276 CentreExt
open scoped ContDiff

/-- Graph node RR-63A-U, manuscript derivative ordering
(RR-63A-CLOSE L48–57; arXiv v1 L.1236,L1204): the smooth source solution
converts the literal differentiated source terms to the stated mixed
pointwise derivatives, on the same within-domain derivative domain. -/
theorem rr63aU_derivativeOrders7 {Λ c K uIn : ℝ} (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hΩ : ContDiffOn ℝ ∞ Ω (regionK (c^2) K uIn))
    (hr : ContDiffOn ℝ ∞ r (regionK (c^2) K uIn))
    (hφ : ContDiffOn ℝ ∞ φ (regionK (c^2) K uIn)) :
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ p ∈ D,
      partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p-
        partialU D (partialV D (partialV D (fun q => Real.log (lapse c q)))) p =
          partialV D (partialU D (partialV D (logLapseError Ω c))) p ∧
      (p.1 < p.2 →
        partialU D (partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q)))) p =
          partialV D (partialV D (partialU D (partialV D (fun q => Real.sqrt (r q)*f q)))) p) := by
  intro D f
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hcl (p : ℝ × ℝ) (hp : p ∈ D) : p ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hpT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 p hp
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hpT)
  have hlog : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    (hΩ.of_le (by simp)).log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hG := garfExact_solution c 3 (by norm_num)
  have hlogG : ContDiffOn ℝ 3 (fun q => Real.log (lapse c q)) D :=
    (hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')).mono hD0
  have hf4 : ContDiffOn ℝ 4 f D := (hφ.of_le (by simp)).sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 4 (phi c) D0).mono hD0)
  intro p hp
  refine ⟨?_,?_⟩
  · rw [← ribLapse2_third_sub5 hs.2.1 hlog hlogG hp,
      ribLapse2_commute_third5 hs.2.1 (hlog.sub hlogG) hp (hcl p hp)]
    rfl
  · intro hlt
    have hw : ContDiffWithinAt ℝ 4 (fun q => Real.sqrt (r q)*f q) D p :=
      (((hr.of_le (by simp) : ContDiffOn ℝ 4 r D) p hp).sqrt (hpos p hp hlt).ne').mul (hf4 p hp)
    exact ribC3phi_fourth_commute_local6 hs.2.1 hcl hp hw

end CriticalCollapse.Ria279
