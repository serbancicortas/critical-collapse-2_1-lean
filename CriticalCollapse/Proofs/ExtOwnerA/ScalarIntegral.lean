module

public import CriticalCollapse.Proofs.Cm232.ScalarWave

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi,
intermediate for source L2135–2144: the actual mixed scalar jet has the
V-integral of the commuted scalar source as its increment. This includes
i=k-1, using C(k-1) of the PDE source, without an extra scalar derivative.
Only the classical solution and positive radius are hypotheses. -/
theorem scalar_mixed_increment {a b T : ℝ} {k i : ℕ} {Λ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω2 r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hi : i+1 ≤ k)
    {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) :
    partialU (Icc a b ×ˢ Icc 0 T) ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (u,V) -
      partialU (Icc a b ×ˢ Icc 0 T) ((partialV (Icc a b ×ˢ Icc 0 T))^[i] φ) (u,0) =
        ∫ t in 0..V, ((partialV (Icc a b ×ˢ Icc 0 T))^[i]
          (Ode4.bn08PhiSource (Icc a b ×ˢ Icc 0 T) r φ)) (u,t) := by
  let D := Icc a b ×ˢ Icc 0 T
  let F := Ode4.bn08PhiSource D r φ
  let g := partialU D ((partialV D)^[i] φ)
  have hD := hs.2.1
  obtain ⟨hF,_,_,heF,_,_⟩ := Bnc04b.auxiliarySources hs hr
  have hsub : ∀ t ∈ Icc 0 V, (u,t) ∈ D :=
    fun t ht => ⟨hu,ht.1,ht.2.trans hV.2⟩
  have hgi : ContDiffOn ℝ 1 ((partialV D)^[i] φ) D :=
    Calc.contDiffOn_iterate_partialV hD i 1
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 1+i ≤ k by omega)))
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
      have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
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
          (hs.2.2.2.2.1.of_le (by exact_mod_cast hi)) (hsub s hs')]
        exact Cm232.scalar_mixed ordConnected_Icc ordConnected_Icc
          ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
          ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩ hs hr hj (hsub s hs')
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

end CriticalCollapse.ExtOwnerA
