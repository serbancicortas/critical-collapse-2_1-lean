module

public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceIntegral
public import CriticalCollapse.Proofs.ExtOwnerC.QuotientContinuity
public import CriticalCollapse.Proofs.Bt233.Edges

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P5IMP-DCONT, actual mixed numerator step of C1
: the difference PDE and equal bottom
normal jets imply continuity of (d_u d_V^i Phi)/V through V=0. The
vertical derivative, its bottom vanishing, and the mixed bottom value
are derived from the actual solutions, including i=k-1. -/
theorem difference_mixed_quotient_continuous {k i : ℕ} {a b T Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hδ : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hε : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rε p)
    (hzero : ∀ u ∈ Icc a b, ∀ j ≤ k,
      ((partialV (Icc a b ×ˢ Icc 0 T))^[j] (fun p => φδ p-φε p)) (u,0) = 0)
    (hi : i+1 ≤ k) :
    ContinuousOn (fun p =>
      partialU (Icc a b ×ˢ Icc 0 T)
        ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => φδ p-φε p)) p/p.2)
      (Icc a b ×ˢ Icc 0 T) := by
  let D := Icc a b ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  let H := fun p => Ode4.bn08PhiSource D rδ φδ p-Ode4.bn08PhiSource D rε φε p
  let g := partialU D ((partialV D)^[i] Φ)
  let S := (partialV D)^[i] H
  have hΦ : ContDiffOn ℝ k Φ D := hδ.2.2.2.2.1.sub hε.2.2.2.2.1
  obtain ⟨hH,heH⟩ := difference_scalar_source hδ hε hrδ hrε
  have hSc : ContinuousOn S D := (Calc.contDiffOn_iterate_partialV hδ.2.1 i 0
    (hH.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn
  have hgc : ContinuousOn g D := (Calc.contDiffOn_partialU hδ.2.1
    (Calc.contDiffOn_iterate_partialV hδ.2.1 i 1
      (hΦ.of_le (by exact_mod_cast (show 1+i ≤ k by omega))))).continuousOn
  have hg0 (u : ℝ) (hu : u ∈ Icc a b) : g (u,0) = 0 :=
    Bt233.partialU_zero_on_trace (uniqueDiffOn_Icc hab)
      (fun s hs => show (s,0) ∈ D from ⟨hs,le_rfl,hT.le⟩)
      (fun s hs => hzero s hs i (by omega)) hu
  have hS0 (u : ℝ) (hu : u ∈ Icc a b) : S (u,0) = 0 := by
    have hbase : ∀ p ∈ D, HasDerivWithinAt (fun u => partialV D Φ (u,p.2)) (H p) (Icc a b) p.1 := by
      intro p hp
      have hh := Calc.hasDerivWithinAt_slice_partialU hp.2
        ((Calc.contDiffOn_partialV hδ.2.1
          (hΦ.of_le (by exact_mod_cast hδ.1))).differentiableOn one_ne_zero p hp)
      rw [heH hp] at hh
      exact hh
    have hd := GGGou2.pureV_mixed_derivative ordConnected_Icc ordConnected_Icc
      ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩ hδ.2.1 i
      (hΦ.of_le (by exact_mod_cast hi))
      (hH.of_le (by exact_mod_cast (show i ≤ k-1 by omega))) hbase (u,0) ⟨hu,le_rfl,hT.le⟩
    have hz := (hasDerivWithinAt_const u (Icc a b) (0:ℝ)).congr
      (fun s hs => hzero s hs (i+1) hi) (hzero u hu (i+1) hi)
    exact (hd.derivWithin (uniqueDiffOn_Icc hab u hu)).symm.trans
      (hz.derivWithin (uniqueDiffOn_Icc hab u hu))
  apply vanishing_vertical_quotient_continuous hab hT hgc hSc ?_ hg0 hS0
  intro u hu v hv
  let J := Icc (0:ℝ) T
  let f := fun t => S (u,t)
  have hf : ContinuousOn f J := hSc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun t ht => ⟨hu,ht⟩)
  have heq (t : ℝ) (ht : t ∈ J) : g (u,t) = ∫ s in 0..t, f s := by
    have hh := difference_mixed_increment (i := i) hab hT hδ hε hrδ hrε hi hu ht
    change g (u,t)-g (u,0) = ∫ s in 0..t, f s at hh
    simpa only [hg0 u hu,sub_zero] using hh
  have : Fact (v ∈ Icc (0:ℝ) T) := ⟨hv⟩
  have hder := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (0:ℝ) T) (t := Icc (0:ℝ) T)
    ((hf.mono (show uIcc (0:ℝ) v ⊆ J by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc le_rfl hv.2)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v) (hf v hv)
  exact hder.congr heq (heq v hv)

end CriticalCollapse.ExtOwnerC
