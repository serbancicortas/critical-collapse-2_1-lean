module

public import CriticalCollapse.Proofs.ExtOwnerA.MixedIntegral
public import CriticalCollapse.Proofs.Cm232.Difference

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-du,
PDE step (main-2026-12-04.tex L2267–2271): the scalar difference has
the difference of the two actual scalar PDE sources. Source regularity
and the frozen mixed equation are derived from the two classical solutions. -/
theorem difference_scalar_source {k : ℕ} {a b T Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hδ : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hε : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rε p) :
    let D := Icc a b ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    let H := fun p => Ode4.bn08PhiSource D rδ φδ p-Ode4.bn08PhiSource D rε φε p
    ContDiffOn ℝ (k-1:ℕ) H D ∧ EqOn (partialU D (partialV D Φ)) H D := by
  dsimp only
  have sδ := Bnc04b.auxiliarySources hδ hrδ
  have sε := Bnc04b.auxiliarySources hε hrε
  refine ⟨sδ.1.sub sε.1,?_⟩
  let D := Icc a b ×ˢ Icc 0 T
  have hdδ := (Calc.contDiffOn_partialV hδ.2.1
    (hδ.2.2.2.2.1.of_le (by exact_mod_cast hδ.1))).differentiableOn one_ne_zero
  have hdε := (Calc.contDiffOn_partialV hε.2.1
    (hε.2.2.2.2.1.of_le (by exact_mod_cast hε.1))).differentiableOn one_ne_zero
  have he : EqOn (partialV D (fun p => φδ p-φε p))
      (fun p => partialV D φδ p-partialV D φε p) D := by
    intro p hp
    exact DoubleNull.partialV_sub (hδ.2.1 p hp)
      (hδ.2.2.2.2.1.differentiableOn (by exact_mod_cast (show k ≠ 0 by have := hδ.1; omega)) p hp)
      (hε.2.2.2.2.1.differentiableOn (by exact_mod_cast (show k ≠ 0 by have := hε.1; omega)) p hp)
  intro p hp
  rw [Calc.partialU_congr he hp,DoubleNull.partialU_sub (hδ.2.1 p hp) (hdδ p hp) (hdε p hp),
    sδ.2.2.2.1 hp,sε.2.2.2.1 hp]

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-du,
PDE integration step (main-2026-12-04.tex L2267–2271): every mixed
low-order difference jet is the V integral of its actual commuted source,
including the top i=k-1 case. No integral inequality is assumed. -/
theorem difference_mixed_increment {k i : ℕ} {a b T Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hδ : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hε : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rε p) (hi : i+1 ≤ k)
    {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) :
    let D := Icc a b ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    partialU D ((partialV D)^[i] Φ) (u,V)-partialU D ((partialV D)^[i] Φ) (u,0) =
      ∫ t in 0..V, ((partialV D)^[i]
        (fun p => Ode4.bn08PhiSource D rδ φδ p-Ode4.bn08PhiSource D rε φε p)) (u,t) := by
  dsimp only
  obtain ⟨hH,heH⟩ := difference_scalar_source hδ hε hrδ hrε
  exact ExtOwnerA.mixed_increment_of_source hab hT hδ.1
    (hδ.2.2.2.2.1.sub hε.2.2.2.2.1) hH heH hi hu hV

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-du,
full commutator step (main-2026-12-04.tex L2267–2271): the actual
commuted difference source equals its forcing minus the complete finite
binomial convolution. The highest mixed identity follows from the PDE,
with only Ck scalar regularity. -/
theorem difference_source_convolution {k i : ℕ} {a b T Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hδ : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hε : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rε p) (hi : i+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc 0 T) :
    let D := Icc a b ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    let H := fun p => Ode4.bn08PhiSource D rδ φδ p-Ode4.bn08PhiSource D rε φε p
    2*((partialV D)^[i] H) p = ((partialV D)^[i] (Cm232.differenceForcing D rδ rε φε)) p-
      ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
        (partialU D ((partialV D)^[j] (fun q => Real.log (rδ q))) p*((partialV D)^[i-j+1] Φ) p+
          ((partialV D)^[j+1] (fun q => Real.log (rδ q))) p*Cm232.mixedV (Icc a b) D (i-j) Φ p) := by
  dsimp only
  let D := Icc a b ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  let H := fun p => Ode4.bn08PhiSource D rδ φδ p-Ode4.bn08PhiSource D rε φε p
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  obtain ⟨hH,heH⟩ := difference_scalar_source hδ hε hrδ hrε
  have hbase : ∀ q ∈ D, HasDerivWithinAt (fun u => partialV D Φ (u,q.2)) (H q) (Icc a b) q.1 := by
    intro q hq
    have hh := Calc.hasDerivWithinAt_slice_partialU hq.2
      ((Calc.contDiffOn_partialV hδ.2.1
        ((hδ.2.2.2.2.1.sub hε.2.2.2.2.1).of_le (by exact_mod_cast hδ.1))).differentiableOn one_ne_zero q hq)
    rw [heH hq] at hh
    exact hh
  have hm := (GGGou2.pureV_mixed_derivative ordConnected_Icc ordConnected_Icc hJn hδ.2.1 i
    ((hδ.2.2.2.2.1.sub hε.2.2.2.2.1).of_le (by exact_mod_cast hi))
    (hH.of_le (by exact_mod_cast (show i ≤ k-1 by omega))) hbase p hp).derivWithin
      (uniqueDiffOn_Icc hab p.1 hp.1)
  have he := Cm232.difference_commuted ordConnected_Icc ordConnected_Icc hIn hJn hδ hε hrδ hrε hi hp
  change Cm232.mixedV (Icc a b) D (i+1) Φ p = ((partialV D)^[i] H) p at hm
  dsimp only at he
  rw [hm] at he
  obtain ⟨hU,hV⟩ := Cm232.log_coefficients hδ.2.1
    (hδ.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hrδ hp
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Function.iterate_zero_apply,
    Nat.sub_zero,Nat.zero_add,Function.iterate_one]
  rw [hU,hV]
  unfold Cm232.waveCommutator at he
  linarith

end CriticalCollapse.ExtOwnerC
