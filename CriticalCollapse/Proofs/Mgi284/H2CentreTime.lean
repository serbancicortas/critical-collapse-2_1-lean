module

public import CriticalCollapse.Proofs.Mgi284.H2FullGeometry

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`:
a differentiable Bondi field constant along the centre has zero time derivative
there, using a nondegenerate within-domain centre interval. -/
theorem mgH2_centre_partialU_zero {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ F : ℝ × ℝ → ℝ} {a c t : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (hF : DifferentiableOn ℝ F (bondiImage D r a))
    (hcentre : ∀ u ∈ Ico 0 a, F (uB D r u,0) = c) (ht : t ∈ Ico 0 a) :
    partialU (bondiImage D r a) F (uB D r t,0) = 0 := by
  let t1 := (t + a) / 2
  have ht1 : t < t1 := by dsimp only [t1]; linarith [ht.2]
  have ht1a : t1 < a := by dsimp only [t1]; linarith [ht.2]
  let s0 := uB D r t
  let s1 := uB D r t1
  let J := Icc s0 s1
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hs : s0 < s1 := hmono ⟨ht.1,ht.2.le⟩ ⟨ht.1.trans ht1.le,ht1a.le⟩ ht1
  have hmap : MapsTo (fun s : ℝ => (s,(0 : ℝ))) J (bondiImage D r a) := by
    intro s hs'
    obtain ⟨u,hu,hus⟩ := uB_exists_time hd hΛ hDp hv ht ht1.le ht1a hs'
    have huI : u ∈ Ico 0 a := ⟨ht.1.trans hu.1,hu.2.trans_lt ht1a⟩
    have hp := diag_mem_deltaP huI
    have hz : r (u,u) = 0 := (hd.2.2.2.2.2.2.1 _ (hDp hp)).2.mpr rfl
    exact ⟨(u,u),hp,by simp only [chartMap,hus,hz]⟩
  have hEq : ∀ s ∈ J, F (s,0) = c := by
    intro s hs'
    obtain ⟨u,hu,hus⟩ := uB_exists_time hd hΛ hDp hv ht ht1.le ht1a hs'
    rw [← hus]
    exact hcentre u ⟨ht.1.trans hu.1,hu.2.trans_lt ht1a⟩
  have hleft : s0 ∈ J := ⟨le_rfl,hs.le⟩
  have hline : HasDerivWithinAt (fun s : ℝ => (s,(0 : ℝ))) (1,0) J s0 :=
    (hasDerivWithinAt_id s0 J).prodMk (hasDerivWithinAt_const s0 J (0 : ℝ))
  have hdF := (hF _ (hmap hleft)).hasFDerivWithinAt.comp_hasDerivWithinAt s0 hline hmap
  change HasDerivWithinAt (fun s : ℝ => F (s,0))
    (partialU (bondiImage D r a) F (s0,0)) J s0 at hdF
  have hd0 : HasDerivWithinAt (fun s : ℝ => F (s,0)) 0 J s0 :=
    (hasDerivWithinAt_const s0 J c).congr hEq (hEq s0 hleft)
  have hUD : UniqueDiffWithinAt ℝ J s0 := uniqueDiffOn_Icc hs s0 hleft
  exact hdF.derivWithin hUD |>.symm.trans (hd0.derivWithin hUD)

/-- Graph node `MG-H2#coeff-kappa`:
the normalized centre values γ=2 and γbar=1 have zero Bondi time derivatives. -/
theorem mgH2_centre_gamma_time {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a t : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (ht : t ∈ Ico 0 a) :
    partialU (bondiImage D r a) (bondiGam D Ω r a) (uB D r t,0) = 0 ∧
    partialU (bondiImage D r a) (bondiGamBar D r a) (uB D r t,0) = 0 := by
  have hval : ∀ u ∈ Ico 0 a,
      bondiGam D Ω r a (uB D r u,0) = 2 ∧ bondiGamBar D r a (uB D r u,0) = 1 := by
    intro u hu
    have hp := diag_mem_deltaP hu
    have hz : r (u,u) = 0 := (hd.2.2.2.2.2.2.1 _ (hDp hp)).2.mpr rfl
    have hq : (uB D r u,0) = chartMap (uB D r) r (u,u) := by simp only [chartMap,hz]
    rw [hq]
    simp only [bondiGam,bondiGamBar,bondiPullback,left_inv hΛ hd ha hDp hv hp]
    have hh := (mgBondiEq_mass_centre hΛ hd hDp hv).2 u hu
    exact ⟨hh.2,hh.1⟩
  refine ⟨mgH2_centre_partialU_zero hΛ hd ha hDp hv
    ((mgH2_full_gamma_C2 hΛ hd ha hDp hv).differentiableOn (by norm_num))
    (fun u hu => (hval u hu).1) ht,
    mgH2_centre_partialU_zero hΛ hd ha hDp hv (fullBondi_geometric_regularity hΛ hd ha hDp hv).1
      (fun u hu => (hval u hu).2) ht⟩

end CriticalCollapse.Mgi284
