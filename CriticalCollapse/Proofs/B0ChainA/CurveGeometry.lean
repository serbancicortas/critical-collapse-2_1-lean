module

public import CriticalCollapse.Proofs.B0ChainA.Glue
public import CriticalCollapse.Proofs.Riasm275.MetricRegion
public import CriticalCollapse.Proofs.Rii153.RegionGeometry

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 Elem

/-- Graph node B0-SOL#glue-across-C (BRANCH-ZERO L.393-398): restricting
an interior-dense source domain to an open collar preserves the within-domain
calculus, including its boundary points. -/
theorem glue_domain_inter_open {D O : Set (ℝ × ℝ)}
    (hD : Reg41LocalDomain D D) (hO : IsOpen O) :
    Reg41LocalDomain (D ∩ O) (D ∩ O) := by
  refine ⟨Subset.rfl, fun _ _ => self_mem_nhdsWithin, ?_, ?_⟩
  · intro p hp
    exact (hD.unique p hp.1).inter (hO.mem_nhds hp.2)
  · intro p hp
    rw [interior_inter, hO.interior_eq]
    apply (mem_closure_iff_nhds).2
    intro U hU
    have hh := (mem_closure_iff_nhds.1 (hD.interiorDense hp.1)) (U ∩ O)
      (inter_mem hU (hO.mem_nhds hp.2))
    obtain ⟨q,hqU,hqI⟩ := hh
    exact ⟨q,hqU.1,hqI,hqU.2⟩

/-- Graph node B0-SOL#glue-across-C (BRANCH-ZERO L.393): the actual
Region I and Region II support all-order within-domain calculus, and the
noncentral part of Region I is an open collar in its source domain. -/
theorem glue_physical_domains {n : ℕ} {Λ uIn : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0)
    (hP1 : b0K n Λ * |uIn| ^ (b0c n ^ 2 + 1) < 1) :
    Reg41LocalDomain (B0.regionI n Λ uIn) (B0.regionI n Λ uIn) ∧
    Reg41LocalDomain (B0.regionII n Λ uIn) (B0.regionII n Λ uIn) ∧
    Reg41LocalDomain (B0.regionI n Λ uIn ∩ {p | p.1 < p.2})
      (B0.regionI n Λ uIn ∩ {p | p.1 < p.2}) := by
  have hRI : B0.regionI n Λ uIn = Ri211.regionK (b0c n ^ 2) (b0K n Λ) uIn := by
    ext p
    simp only [B0.regionI, Ri211.regionK, b0vC]
    ring_nf
  have hI : Reg41LocalDomain (B0.regionI n Λ uIn) (B0.regionI n Λ uIn) := by
    rw [hRI]
    exact ⟨Subset.rfl, fun _ _ => self_mem_nhdsWithin,
      Riabc272.riaBc_region_uniqueDiff (sq_nonneg _) (b0K_pos n hΛ) huIn hP1,
      Riasm275.MetricBridge.region_subset_closure_interior
        (sq_nonneg _) (b0K_pos n hΛ) huIn hP1⟩
  have hRII : B0.regionII n Λ uIn =
      XiOde.regionII uIn (XiOde.paperCurve Λ (b0c n)) := by
    ext p
    simp only [B0.regionII, XiOde.regionII, XiOde.paperCurve, XiOde.sourceCurve,
      b0vC, b0K, b0z, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨hu,hu0,hlo,hhi⟩
      exact ⟨⟨hu,hu0⟩,by simpa [abs_of_neg hu0] using hlo,hhi⟩
    · rintro ⟨⟨hu,hu0⟩,hlo,hhi⟩
      exact ⟨hu,hu0,by simpa [abs_of_neg hu0] using hlo,hhi⟩
  obtain ⟨hU,hDense⟩ := Rii153.sourceRegionII_calculus uIn Λ (b0c n) hΛ
  rw [← hRII] at hU hDense
  exact ⟨hI,⟨Subset.rfl,fun _ _ => self_mem_nhdsWithin,hU,hDense⟩,
    glue_domain_inter_open hI (isOpen_lt continuous_fst continuous_snd)⟩

/-- Graph node B0-SOL#glue-across-C (BRANCH-ZERO L.393): the speed
of the physical matching curve is positive, including on the initial edge. -/
theorem glue_curve_speed (n : ℕ) {Λ u : ℝ} (hΛ : Λ < 0) (hu : u < 0) :
    HasDerivAt (b0vC n Λ)
      (b0K n Λ * (b0c n ^ 2 + 2) * |u| ^ (b0c n ^ 2 + 1)) u ∧
    0 < b0K n Λ * (b0c n ^ 2 + 2) * |u| ^ (b0c n ^ 2 + 1) := by
  have hpow := ((hasDerivAt_id u).neg.rpow_const
    (p := b0c n ^ 2 + 2) (Or.inl (by dsimp; linarith : (-id) u ≠ 0))).const_mul (-b0K n Λ)
  have he : b0vC n Λ =ᶠ[𝓝 u] (fun t : ℝ => -b0K n Λ * (-t) ^ (b0c n ^ 2 + 2)) := by
    filter_upwards [eventually_lt_nhds hu] with t ht
    simp only [b0vC, abs_of_neg ht]
  refine ⟨?_, mul_pos (mul_pos (b0K_pos n hΛ) (by positivity))
    (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)⟩
  have hh := hpow.congr_of_eventuallyEq he
  convert hh using 1
  simp only [abs_of_neg hu, Pi.neg_apply, id_eq]
  ring_nf

end CriticalCollapse.B0ChainA
