module

public import CriticalCollapse.Proofs.Smr207.Step

@[expose] public section
namespace CriticalCollapse.Gt214
open Set Metric

/-- Graph node GT-23, Step 3: compactness of
the bottom edge in the relatively open development supplies a full bottom
collar extending strictly past the right edge, while staying off the centre. -/
theorem gt23_bottom_extension_collar {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ rIn φd D Ω r φ)
    (hu : u₁ < u₂) (hv : v₁ < v₂) (hsep : u₂ < v₁)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hB : Icc u₁ u₂ ×ˢ {v₁} ⊆ D) :
    ∃ B w : ℝ, u₂ < B ∧ B < v₁ ∧ v₁ < w ∧
      Icc u₁ B ×ˢ Icc v₁ w ⊆ D := by
  obtain ⟨O,hO,hDO⟩ := hd.2.2.1
  have hBO : Icc u₁ u₂ ×ˢ ({v₁} : Set ℝ) ⊆ O := fun p hp => (hDO ▸ hB hp).1
  obtain ⟨ε,hε,hnb⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hO hBO
  let e := min (ε/4) (min ((v₁-u₂)/4) ((v₂-v₁)/4))
  have he : 0 < e := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have heε : e ≤ ε/4 := min_le_left _ _
  have hes : e ≤ (v₁-u₂)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hev : e ≤ (v₂-v₁)/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hc := hRT (show ((u₁,v₂) : ℝ × ℝ) ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂ from
    ⟨⟨le_rfl,hu.le⟩,hv.le,le_rfl⟩)
  refine ⟨u₂+e,v₁+e,by linarith,by linarith,by linarith,?_⟩
  intro p hp
  rw [hDO]
  have hpT : p ∈ domainOfDependence rIn :=
    ⟨hc.1.trans hp.1.1,by linarith [hp.1.2,hp.2.1],by linarith [hp.2.2,hc.2.2]⟩
  refine ⟨hnb ?_,hpT⟩
  have href : (min p.1 u₂,v₁) ∈ Icc u₁ u₂ ×ˢ ({v₁} : Set ℝ) :=
    ⟨⟨le_min hp.1.1 hu.le,min_le_right _ _⟩,rfl⟩
  apply mem_cthickening_of_dist_le p (min p.1 u₂,v₁) ε _ href
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le
  · by_cases hp₂ : p.1 ≤ u₂
    · rw [min_eq_left hp₂,sub_self,abs_zero]; exact hε.le
    · rw [min_eq_right (le_of_not_ge hp₂),abs_of_nonneg (by linarith [le_of_not_ge hp₂])]
      linarith [hp.1.2]
  · rw [abs_of_nonneg (by linarith [hp.2.1])]; linarith [hp.2.2]

/-- Graph node GT-23, Step 3: if the top
edge is below I_T, the left edge has a collar extending above it. -/
theorem gt23_left_extension_collar {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ}
    {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ rIn φd D Ω r φ)
    (hu : u₁ < u₂) (hv : v₁ < v₂) (hsep : u₂ < v₁) (htop : v₂ < 2*rIn)
    (hRT : Icc u₁ u₂ ×ˢ Icc v₁ v₂ ⊆ domainOfDependence rIn)
    (hL : {u₁} ×ˢ Icc v₁ v₂ ⊆ D) :
    ∃ V a : ℝ, v₂ < V ∧ V < 2*rIn ∧ u₁ < a ∧ a < u₂ ∧
      Icc u₁ a ×ˢ Icc v₁ V ⊆ D := by
  obtain ⟨O,hO,hDO⟩ := hd.2.2.1
  have hLO : ({u₁} : Set ℝ) ×ˢ Icc v₁ v₂ ⊆ O := fun p hp => (hDO ▸ hL hp).1
  obtain ⟨ε,hε,hnb⟩ := (isCompact_singleton.prod isCompact_Icc).exists_cthickening_subset_open hO hLO
  let e := min (ε/4) (min ((u₂-u₁)/4) ((2*rIn-v₂)/4))
  have he : 0 < e := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have heε : e ≤ ε/4 := min_le_left _ _
  have heu : e ≤ (u₂-u₁)/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hev : e ≤ (2*rIn-v₂)/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hc := hRT (show ((u₁,v₂) : ℝ × ℝ) ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂ from
    ⟨⟨le_rfl,hu.le⟩,hv.le,le_rfl⟩)
  refine ⟨v₂+e,u₁+e,by linarith,by linarith,by linarith,by linarith,?_⟩
  intro p hp
  rw [hDO]
  have hpT : p ∈ domainOfDependence rIn :=
    ⟨hc.1.trans hp.1.1,by linarith [hp.1.2,hp.2.1],by linarith [hp.2.2]⟩
  refine ⟨hnb ?_,hpT⟩
  have href : (u₁,min p.2 v₂) ∈ ({u₁} : Set ℝ) ×ˢ Icc v₁ v₂ :=
    ⟨rfl,le_min hp.2.1 hv.le,min_le_right _ _⟩
  apply mem_cthickening_of_dist_le p (u₁,min p.2 v₂) ε _ href
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  apply max_le
  · rw [abs_of_nonneg (by linarith [hp.1.1])]; linarith [hp.1.2]
  · by_cases hp₂ : p.2 ≤ v₂
    · rw [min_eq_left hp₂,sub_self,abs_zero]; exact hε.le
    · rw [min_eq_right (le_of_not_ge hp₂),abs_of_nonneg (by linarith [le_of_not_ge hp₂])]
      linarith [hp.2.2]

end CriticalCollapse.Gt214
