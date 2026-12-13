module

public import CriticalCollapse.Proofs.Cm232.ScalarWave

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph nodes P5IMP-A2 and P:main-proposition-auxiliary-exterior-region#pointwise-du-phi
(source L2113–2117, L2135–2144): a Ck field with its C(k-1) mixed PDE
source has the V-integral identity through the top mixed order. -/
theorem mixed_increment_of_source {a b T : ℝ} {k i : ℕ}
    {φ H : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hk : 2 ≤ k)
    (hφ : ContDiffOn ℝ k φ (Icc a b ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ (k-1:ℕ) H (Icc a b ×ˢ Icc 0 T))
    (heH : EqOn (partialU (Icc a b ×ˢ Icc 0 T)
      (partialV (Icc a b ×ˢ Icc 0 T) φ)) H (Icc a b ×ˢ Icc 0 T))
    (hi : i+1 ≤ k)
    {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) :
    partialU (Icc a b ×ˢ Icc 0 T) ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (u,V) -
      partialU (Icc a b ×ˢ Icc 0 T) ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (u,0) =
        ∫ t in 0..V, ((partialV (Icc a b ×ˢ Icc 0 T))^[i]
          H) (u,t) := by
  let D := Icc a b ×ˢ Icc 0 T
  let F := H
  let g := partialU D ((partialV D)^[i] φ)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hF := hH
  have heF := heH
  have hsub : ∀ t ∈ Icc 0 V, (u,t) ∈ D :=
    fun t ht => ⟨hu,ht.1,ht.2.trans hV.2⟩
  have hgi : ContDiffOn ℝ 1 ((partialV D)^[i] φ) D :=
    Calc.contDiffOn_iterate_partialV hD i 1
      (hφ.of_le (by exact_mod_cast (show 1+i ≤ k by omega)))
  have hgc : ContinuousOn (fun t => g (u,t)) (Icc 0 V) :=
    (Calc.contDiffOn_partialU hD hgi).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsub
  have hFc : ContinuousOn (fun t => ((partialV D)^[i] F) (u,t)) (Icc 0 V) :=
    (Calc.contDiffOn_iterate_partialV hD i 0
      (hF.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hsub
  have hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt (fun t => g (u,t))
      (((partialV D)^[i] F) (u,t)) (Icc 0 V) t := by
    intro t ht
    cases i with
    | zero =>
      have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by exact_mod_cast hk)
      have hh := Calc.hasDerivWithinAt_slice_partialV hu
        ((Calc.contDiffOn_partialU hD hφ2).differentiableOn one_ne_zero (u,t) (hsub t ht))
      rw [Calc.partialV_partialU_comm hD
        (Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
          ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
          ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩)
        hφ2 (hsub t ht),heF (hsub t ht)] at hh
      exact hh.mono (Icc_subset_Icc le_rfl hV.2)
    | succ j =>
      have hj : j+1 ≤ k := by omega
      have he : ∀ s ∈ Icc 0 V, g (u,s) = ((partialV D)^[j] F) (u,s) := by
        intro s hs'
        dsimp only [g]
        rw [← Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hD
          (hφ.of_le (by exact_mod_cast hi)) (hsub s hs')]
        have hbase : ∀ p ∈ D, HasDerivWithinAt
            (fun u => partialV D φ (u,p.2)) (H p) (Icc a b) p.1 := by
          intro p hp
          have hh := Calc.hasDerivWithinAt_slice_partialU hp.2
            ((Calc.contDiffOn_partialV hD
              (hφ.of_le (by exact_mod_cast hk))).differentiableOn one_ne_zero p hp)
          rw [heH hp] at hh
          exact hh
        exact (GGGou2.pureV_mixed_derivative ordConnected_Icc ordConnected_Icc
          ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩ hD j
          (hφ.of_le (by exact_mod_cast (show j+1 ≤ k by omega)))
          (hH.of_le (by exact_mod_cast (show j ≤ k-1 by omega)))
          hbase (u,s) (hsub s hs')).derivWithin (uniqueDiffOn_Icc hab u hu)
      have hreg : ContDiffOn ℝ 1 ((partialV D)^[j] F) D :=
        Calc.contDiffOn_iterate_partialV hD j 1
          (hF.of_le (by exact_mod_cast (show 1+j ≤ k-1 by omega)))
      have hh := (Calc.hasDerivWithinAt_slice_partialV hu
        (hreg.differentiableOn one_ne_zero (u,t) (hsub t ht))).mono
          (Icc_subset_Icc le_rfl hV.2)
      have hh' : HasDerivWithinAt (fun s => ((partialV D)^[j] F) (u,s))
          (((partialV D)^[j+1] F) (u,t)) (Icc 0 V) t := by
        simpa only [Function.iterate_succ_apply'] using hh
      exact hh'.congr he (he t ht)
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hV.1 hgc
  · intro t ht
    exact (hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · exact hFc.intervalIntegrable_of_Icc hV.1

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE §2.4, identity (2.4.1)):
the commuted rectangle identity uses only Ck of the field and C(k-1) of
its PDE source. The top commuted source is integrated rather than
requiring another classical derivative of the field. -/
theorem rectangle_source_identity {a b T : ℝ} {k i : ℕ}
    {φ H : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T) (hk : 2 ≤ k)
    (hφ : ContDiffOn ℝ k φ (Icc a b ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ (k-1:ℕ) H (Icc a b ×ˢ Icc 0 T))
    (heH : EqOn (partialU (Icc a b ×ˢ Icc 0 T)
      (partialV (Icc a b ×ˢ Icc 0 T) φ)) H (Icc a b ×ˢ Icc 0 T))
    (hi : i+1 ≤ k) {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) :
    ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (u,V)-
      ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (u,0) =
    ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (b,V)-
      ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (b,0)-
      ∫ s in u..b, ∫ t in 0..V,
        ((partialV (Icc a b ×ˢ Icc 0 T))^[i] H) (s,t) := by
  let D := Icc a b ×ˢ Icc 0 T
  let f := ((partialV D)^[i] φ)
  let g := fun s => f (s,V)-f (s,0)
  let dg := fun s => partialU D f (s,V)-partialU D f (s,0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hreg : ContDiffOn ℝ 1 f D :=
    Calc.contDiffOn_iterate_partialV hD i 1
      (hφ.of_le (by exact_mod_cast (show 1+i ≤ k by omega)))
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
  have hzero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hgc : ContinuousOn g (Icc u b) :=
    (hreg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hsub hs,hV⟩)).sub
    (hreg.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hsub hs,hzero⟩))
  have hdc : ContinuousOn dg (Icc u b) :=
    ((Calc.contDiffOn_partialU hD hreg).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hsub hs,hV⟩)).sub
    ((Calc.contDiffOn_partialU hD hreg).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hsub hs,hzero⟩))
  have hd : ∀ s ∈ Icc u b, HasDerivWithinAt g (dg s) (Icc u b) s := by
    intro s hs
    exact ((Calc.hasDerivWithinAt_slice_partialU hV
      (hreg.differentiableOn one_ne_zero (s,V) ⟨hsub hs,hV⟩)).mono hsub).sub
      ((Calc.hasDerivWithinAt_slice_partialU hzero
        (hreg.differentiableOn one_ne_zero (s,0) ⟨hsub hs,hzero⟩)).mono hsub)
  have hftc : (∫ s in u..b, dg s) = g b-g u := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2 hgc
    · intro s hs
      exact (hd s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    · exact hdc.intervalIntegrable_of_Icc hu.2
  have he : (∫ s in u..b, dg s) = ∫ s in u..b, ∫ t in 0..V,
      ((partialV D)^[i] H) (s,t) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hu.2] at hs
    exact mixed_increment_of_source hab hT hk hφ hH heH hi (hsub hs) hV
  rw [he] at hftc
  dsimp only [g,f,D] at hftc
  linarith

end CriticalCollapse.ExtOwnerA
