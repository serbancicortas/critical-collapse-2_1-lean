module

public import CriticalCollapse.Proofs.Bnc181.Main
public import CriticalCollapse.Proofs.Model2.BNC03

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt Bnc181

/-- Graph node BN-17, domain typing: the mixed
closed domain is convex, including its centre and vertex. -/
theorem bn17_convex (u₁ uS X₂ : ℝ) : Convex ℝ (bnc04Domain u₁ uS X₂) := by
  rintro p hp q hq a b ha hb hab
  change u₁ ≤ a*p.1+b*q.1 ∧ a*p.1+b*q.1 ≤ uS ∧
    a*p.1+b*q.1 ≤ a*p.2+b*q.2 ∧ a*p.2+b*q.2 ≤ X₂
  rcases hp with ⟨hp1,hp2,hp3,hp4⟩
  rcases hq with ⟨hq1,hq2,hq3,hq4⟩
  constructor
  · calc
      u₁ = a*u₁+b*u₁ := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
  constructor
  · calc
      _ ≤ a*uS+b*uS := add_le_add (mul_le_mul_of_nonneg_left hp2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
      _ = uS := by rw [← add_mul, hab, one_mul]
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left hp3 ha) (mul_le_mul_of_nonneg_left hq3 hb)
  · calc
      _ ≤ a*X₂+b*X₂ := add_le_add (mul_le_mul_of_nonneg_left hp4 ha) (mul_le_mul_of_nonneg_left hq4 hb)
      _ = X₂ := by rw [← add_mul, hab, one_mul]

/-- Graph node BN-17, domain typing: the
nondegenerate centre triangle lies in K, so K has nonempty interior. -/
theorem bn17_interior_nonempty {u₁ uS X₂ : ℝ} (hu : u₁ < uS) (hX : uS < X₂) :
    (interior (bnc04Domain u₁ uS X₂)).Nonempty := by
  have hsub : centreTriangle u₁ uS ⊆ bnc04Domain u₁ uS X₂ :=
    fun p hp => ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans hX.le⟩
  exact (interior_centreTriangle_nonempty hu).mono (interior_mono hsub)

/-- Graph node BN-17, domain typing:
classical within-K derivatives are unique, including at the vertex. -/
theorem bn17_uniqueDiff {u₁ uS X₂ : ℝ} (hu : u₁ < uS) (hX : uS < X₂) :
    UniqueDiffOn ℝ (bnc04Domain u₁ uS X₂) :=
  uniqueDiffOn_convex (bn17_convex u₁ uS X₂) (bn17_interior_nonempty hu hX)

/-- Graph node BN-17, domain typing (BNC-03 L.63):
every point of K is approached from its interior, so mixed partials commute. -/
theorem bn17_mem_closure_interior {u₁ uS X₂ : ℝ} (hu : u₁ < uS) (hX : uS < X₂) :
    bnc04Domain u₁ uS X₂ ⊆ closure (interior (bnc04Domain u₁ uS X₂)) := by
  rw [(bn17_convex u₁ uS X₂).closure_interior_eq_closure_of_nonempty_interior
    (bn17_interior_nonempty hu hX)]
  exact subset_closure

end CriticalCollapse.Cext206
