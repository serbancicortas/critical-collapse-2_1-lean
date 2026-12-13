module

public import CriticalCollapse.Proofs.Cm232.Residual
public import CriticalCollapse.Proofs.Cm232.ScalarWave

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph nodes P5IMP-A3/A4: the scalar PDE identifies the highest
classical tangential derivative with its continuous commuted source. -/
theorem scalar_mixed_source_eq {a b T Λ : ℝ} {k n : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hn : n+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc 0 T) :
    Cm232.mixedV (Icc a b) (Icc a b ×ˢ Icc 0 T) (n+1) φ p =
      ((partialV (Icc a b ×ˢ Icc 0 T))^[n] (Ode4.bn08PhiSource (Icc a b ×ˢ Icc 0 T) r φ)) p := by
  exact ((Bnc04b.auxiliaryVanishingJets_transverseDerivatives ordConnected_Icc ordConnected_Icc
    ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
    ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩ hs hr).1 n hn p hp).1.derivWithin
      (uniqueDiffOn_Icc hab p.1 hp.1)

/-- Graph nodes P5IMP-A3/A4: joint continuity of all scalar mixed jets,
including the top jet supplied by the PDE rather than C(k+1). -/
theorem scalar_mixed_continuous {a b T Λ : ℝ} {k n : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hn : n ≤ k) :
    ContinuousOn (Cm232.mixedV (Icc a b) (Icc a b ×ˢ Icc 0 T) n φ)
      (Icc a b ×ˢ Icc 0 T) := by
  cases n with
  | zero =>
    have hc := (Calc.contDiffOn_partialU hs.2.1
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k by have := hs.1; omega)))).continuousOn
    apply hc.congr
    intro p hp
    exact Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hs.2.1
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k by have := hs.1; omega))) hp
  | succ n =>
    have hc := (Calc.contDiffOn_iterate_partialV hs.2.1 n 0
      ((Bnc04b.auxiliarySources hs hr).1.of_le
        (by exact_mod_cast (show 0+n ≤ k-1 by omega)))).continuousOn
    exact hc.congr (fun p hp => scalar_mixed_source_eq hab hT hs hr hn hp)

/-- Graph node P5IMP-A3: the within-V derivative of every lower mixed
jet is the next classical mixed jet, including the top PDE derivative. -/
theorem scalar_mixed_hasDeriv_v {a b T Λ : ℝ} {k i : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hi : i+1 ≤ k)
    {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) :
    HasDerivWithinAt (fun v => Cm232.mixedV (Icc a b) (Icc a b ×ˢ Icc 0 T) i φ (u,v))
      (Cm232.mixedV (Icc a b) (Icc a b ×ˢ Icc 0 T) (i+1) φ (u,V)) (Icc 0 T) V := by
  let D := Icc a b ×ˢ Icc 0 T
  have hk : 2 ≤ k := hs.1
  have hsrc := Bnc04b.auxiliarySources hs hr
  cases i with
  | zero =>
    have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hk)
    have hh := Calc.hasDerivWithinAt_slice_partialV hu
      ((Calc.contDiffOn_partialU hs.2.1 hφ2).differentiableOn one_ne_zero (u,V) ⟨hu,hV⟩)
    rw [Calc.partialV_partialU_comm hs.2.1
      (Cm232.product_subset_closure_interior ordConnected_Icc ordConnected_Icc
        ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
        ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩)
      hφ2 ⟨hu,hV⟩,hsrc.2.2.2.1 ⟨hu,hV⟩] at hh
    rw [scalar_mixed_source_eq hab hT hs hr (by omega : 0+1 ≤ k) ⟨hu,hV⟩]
    apply hh.congr
    · intro v hv
      exact Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hs.2.1
        (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k by omega))) ⟨hu,hv⟩
    · exact Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) hs.2.1
        (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k by omega))) ⟨hu,hV⟩
  | succ j =>
    have hreg : ContDiffOn ℝ 1 ((partialV D)^[j] (Ode4.bn08PhiSource D r φ)) D :=
      Calc.contDiffOn_iterate_partialV hs.2.1 j 1
        (hsrc.1.of_le (by exact_mod_cast (show 1+j ≤ k-1 by omega)))
    have hh := Calc.hasDerivWithinAt_slice_partialV hu
      (hreg.differentiableOn one_ne_zero (u,V) ⟨hu,hV⟩)
    have he : ∀ v ∈ Icc 0 T,
        Cm232.mixedV (Icc a b) D (j+1) φ (u,v) =
          ((partialV D)^[j] (Ode4.bn08PhiSource D r φ)) (u,v) :=
      fun v hv => scalar_mixed_source_eq hab hT hs hr (by omega) ⟨hu,hv⟩
    rw [scalar_mixed_source_eq hab hT hs hr hi ⟨hu,hV⟩]
    have hh' : HasDerivWithinAt (fun v => ((partialV D)^[j] (Ode4.bn08PhiSource D r φ)) (u,v))
        (((partialV D)^[j+1] (Ode4.bn08PhiSource D r φ)) (u,V)) (Icc 0 T) V := by
      simpa only [Function.iterate_succ_apply'] using hh
    exact hh'.congr he (he V hV)

end CriticalCollapse.ExtOwnerA
