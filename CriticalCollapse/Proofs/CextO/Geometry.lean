module

public import CriticalCollapse.Model.IsDevelopment
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology CentreExt

/-- The missing top vertex in . -/
def topVertex (R : ℝ) : ℝ × ℝ := (2 * R, 2 * R)

/-- The punctured closed triangle `Delta_o` of. -/
def puncturedTriangle (R : ℝ) : Set (ℝ × ℝ) :=
  domainOfDependence R \ {topVertex R}

/-- Graph node GT-CT-CEXT-O: its domain hypotheses force exactly the
closed triangle with the top vertex removed. -/
theorem gtCtCextO_domain_eq {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ R φd D Ω2 r φ)
    (ho : topVertex R ∉ D) (hfill : puncturedTriangle R ⊆ D) :
    D = puncturedTriangle R := by
  apply Subset.antisymm
  · intro p hp
    exact ⟨hdev.2.1 hp, fun he => ho (he ▸ hp)⟩
  · exact hfill

/-- Graph node GT-CT-CEXT-O: adjoining the missing
vertex fills the whole closed triangle. -/
theorem gtCtCextO_union_vertex {R : ℝ} (hR : 0 < R) :
    puncturedTriangle R ∪ {topVertex R} = domainOfDependence R := by
  ext p
  constructor
  · rintro (hp | hp)
    · exact hp.1
    · rcases hp with rfl
      exact ⟨by dsimp [topVertex]; linarith, le_rfl, le_rfl⟩
  · intro hp
    by_cases he : p = topVertex R
    · exact Or.inr he
    · exact Or.inl ⟨hp, he⟩

/-- Graph node GT-CT-CEXT-O/route-stage1: the closed
restart triangle contains the top vertex. -/
theorem gtCtCextO_top_mem_restart {R η : ℝ} (hη : 0 ≤ η) :
    topVertex R ∈ centreTriangle (2 * R - η) (2 * R) := by
  exact ⟨by dsimp [topVertex]; linarith, le_rfl, le_rfl⟩

/-- Graph node GT-CT-CEXT-O/route-stage1: for positive
restart width, the closed restart triangle is a neighborhood of the top vertex within T. -/
theorem gtCtCextO_restart_mem_nhdsWithin {R η : ℝ} (hη : 0 < η) :
    centreTriangle (2 * R - η) (2 * R) ∈
      𝓝[domainOfDependence R] (topVertex R) := by
  have hu : {p : ℝ × ℝ | 2 * R - η < p.1} ∈ 𝓝 (topVertex R) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds (by dsimp [topVertex]; linarith)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu, self_mem_nhdsWithin] with p hp hpT
  exact ⟨hp.le, hpT.2.1, hpT.2.2⟩

/-- Graph node GT-CT-CEXT-O: away from o, the punctured triangle is a
neighborhood within T, so the within-domain calculus is local there. -/
theorem gtCtCextO_punctured_mem_nhdsWithin {R : ℝ} {p : ℝ × ℝ}
    (hp : p ≠ topVertex R) : puncturedTriangle R ∈ 𝓝[domainOfDependence R] p := by
  exact inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp))

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): T is closed. -/
theorem isClosed_triangle (R : ℝ) : IsClosed (domainOfDependence R) := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): the closed nondegenerate
triangle is the closure of its convex open interior. -/
theorem closure_interior_triangle {R : ℝ} (hR : 0 < R) :
    closure (interior (domainOfDependence R)) = domainOfDependence R := by
  apply Subset.antisymm (closure_minimal interior_subset (isClosed_triangle R))
  intro p hp
  exact mem_closure_interior_centreTriangle (a := 0) (b := 2 * R) (by linarith) hp

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): o is a boundary point,
so removing o preserves every interior point of T. -/
theorem top_not_mem_interior (R : ℝ) : topVertex R ∉ interior (domainOfDependence R) := by
  intro h
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hp : (2 * R + δ / 2, 2 * R) ∈ Metric.ball (topVertex R) δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [topVertex, Real.dist_eq, sub_self, abs_zero]
    rw [show 2 * R + δ / 2 - 2 * R = δ / 2 by ring, abs_of_pos (by positivity)]
    exact max_lt (by linarith) hδ
  have hbad := hb hp
  have he := hbad.2.1
  dsimp at he
  linarith

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L753): o is approached by
regular-centre points already in the punctured development. -/
theorem top_mem_closure_punctured_center {R : ℝ} (hR : 0 < R) :
    topVertex R ∈ closure (puncturedTriangle R ∩ centerLine) := by
  have hinterval : 2 * R ∈ closure (Ico (0 : ℝ) (2 * R)) := by
    rw [closure_Ico (by linarith : (0 : ℝ) ≠ 2 * R)]
    exact right_mem_Icc.mpr (by linarith)
  have hc : Continuous (fun t : ℝ => (t, t)) := continuous_id.prodMk continuous_id
  have h := hc.continuousWithinAt.mem_closure_image hinterval
  apply closure_mono (s := (fun t : ℝ => (t, t)) '' Ico 0 (2 * R)) ?_ h
  rintro p ⟨t, ht, rfl⟩
  refine ⟨⟨⟨ht.1, le_rfl, ht.2.le⟩, ?_⟩, rfl⟩
  intro he
  have hte := congrArg Prod.fst he
  dsimp [topVertex] at hte
  linarith [ht.2]

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): removing the extreme
top vertex leaves a convex carrier, used for lower-order mean value bounds. -/
theorem convex_puncturedTriangle (R : ℝ) : Convex ℝ (puncturedTriangle R) := by
  have he : puncturedTriangle R = domainOfDependence R ∩ {p : ℝ × ℝ | p.1 < 2 * R} := by
    ext p
    constructor
    · intro hp
      refine ⟨hp.1, lt_of_le_of_ne (hp.1.2.1.trans hp.1.2.2) ?_⟩
      intro he
      apply hp.2
      exact Prod.ext he (by dsimp [topVertex]; linarith [hp.1.2.1, hp.1.2.2])
    · intro hp
      refine ⟨hp.1, ?_⟩
      intro he
      have he' := congrArg Prod.fst he
      dsimp [topVertex] at he'
      have hlt : p.1 < 2 * R := hp.2
      linarith
  rw [he]
  exact (convex_centreTriangle 0 (2 * R)).inter
    ((convex_Iio (2 * R)).linear_preimage (LinearMap.fst ℝ ℝ ℝ))

/-- Graph node GT-CT-CEXT-O/route-pers-extension (CT L752): T is compact, so a
continuous extension of a top derivative is bounded there. -/
theorem isCompact_triangle (R : ℝ) : IsCompact (domainOfDependence R) := by
  apply ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * R))).of_isClosed_subset (isClosed_triangle R)
  intro p hp
  exact ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩

end CriticalCollapse.CextO
