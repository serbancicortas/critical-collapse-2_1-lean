module

public import CriticalCollapse.Proofs.ExtOwnerA.ScalarMixedRegularity
public import CriticalCollapse.Proofs.P5a288.Energies

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph nodes P5IMP-A3/A4: all calculus of the actual Taylor-subtracted
scalar jets follows from the source solution, its bottom jets and outgoing
Taylor trace. In particular the highest mixed jet is continuous without
requiring a further pure derivative or higher u regularity of the Taylor
coefficients. -/
theorem renormalized_scalar_jet_calculus {a b T Λ : ℝ} {k : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p)
    (c : ℕ → ℝ → ℝ) (hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a b))
    (hjets : ∀ u ∈ Icc a b, ∀ j ≤ k,
      ((partialV (Icc a b ×ˢ Icc 0 T))^[j] φ) (u,0) = c j u)
    (hedge : ∀ V ∈ Icc 0 T, φ (b,V) = Ode.taylorPoly k (fun j => c j b) V) :
    let D := Icc a b ×ˢ Icc 0 T
    let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
    (∀ j ≤ k, ContinuousOn ((partialV D)^[j] ψ) D) ∧
    (∀ j ≤ k, ContinuousOn (Cm232.mixedV (Icc a b) D j ψ) D) ∧
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k,
      HasDerivWithinAt (fun s => ((partialV D)^[j] ψ) (s,V))
        (Cm232.mixedV (Icc a b) D j ψ (u,V)) (Icc a b) u) ∧
    (∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      HasDerivWithinAt (fun v => Cm232.mixedV (Icc a b) D i ψ (u,v))
        (Cm232.mixedV (Icc a b) D (i+1) ψ (u,V)) (Icc 0 T) V) ∧
    (∀ u ∈ Icc a b, ∀ j ≤ k, Cm232.mixedV (Icc a b) D j ψ (u,0) = 0) ∧
    (∀ V ∈ Icc 0 T, ∀ j ≤ k, ((partialV D)^[j] ψ) (b,V) = 0) := by
  dsimp only
  let D := Icc a b ×ˢ Icc 0 T
  let ψ := fun p => φ p-Ren227.taylorVPart k c 0 p
  let dc := fun j u => derivWithin (c j) (Icc a b) u
  have hk : 2 ≤ k := hs.1
  have hI := uniqueDiffOn_Icc hab
  have hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1,mem_univ _⟩
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hn (j : ℕ) (hj : j ≤ k) : EqOn ((partialV D)^[j] ψ)
      (fun p => ((partialV D)^[j] φ) p-Ren227.taylorVPart k c j p) D :=
    Ren227.iterate_partialV_sub_taylor hDI hs.2.1 hs.2.2.2.2.1 c hc hj
  have hfu (j : ℕ) (hj : j ≤ k) (p : ℝ × ℝ) (hp : p ∈ D) :=
    Cm232.scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc hIn hJn hs hr hj hp
  have hm (j : ℕ) (hj : j ≤ k) (p : ℝ × ℝ) (hp : p ∈ D) :
      Cm232.mixedV (Icc a b) D j ψ p = Cm232.mixedV (Icc a b) D j φ p-
        Ren227.taylorVPart k dc j p :=
    Cm232.mixed_sub_taylor hI hs.2.1 hs.2.2.2.2.1 c hc hj hp (hfu j hj p hp)
  have hdc (j : ℕ) (hj : j ≤ k) : ContinuousOn (dc j) (Icc a b) := by
    have he : ∀ u ∈ Icc a b, dc j u = Cm232.mixedV (Icc a b) D j φ (u,0) := by
      intro u hu
      exact (derivWithin_congr (fun s hs' => (hjets s hs' j hj).symm) (hjets u hu j hj).symm)
    exact ((scalar_mixed_continuous hab hT hs hr hj).comp
      (continuous_id.prodMk continuous_const).continuousOn
        (fun u hu => ⟨hu,le_rfl,hT.le⟩)).congr he
  have htcont (j : ℕ) (hj : j ≤ k) : ContinuousOn (Ren227.taylorVPart k dc j) D := by
    have hc' : ContinuousOn (fun p : ℝ × ℝ => ∑ l ∈ Finset.range (k-j+1),
        dc (j+l) p.1*p.2^l/(l.factorial:ℝ)) D := by
      apply continuousOn_finsetSum
      intro l hl
      exact (((hdc (j+l) (by have := Finset.mem_range.mp hl; omega)).comp
        continuous_fst.continuousOn (fun p hp => hp.1)).mul
          (continuous_snd.pow l).continuousOn).div_const _
    exact hc'.congr (fun p hp => Cm232.taylorVPart_shifted k dc hj p)
  have hdu : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ j ≤ k,
      HasDerivWithinAt (fun s => ((partialV D)^[j] ψ) (s,V))
        (Cm232.mixedV (Icc a b) D j ψ (u,V)) (Icc a b) u := by
    intro u hu V hV j hj
    have hh := (hfu j hj (u,V) ⟨hu,hV⟩).sub
      (Cm232.taylor_hasDeriv_u hI k c hc j hu).differentiableWithinAt
    have hd := hh.congr (fun s hs' => hn j hj ⟨hs',hV⟩) (hn j hj ⟨hu,hV⟩)
    exact hd.hasDerivWithinAt
  refine ⟨?_,?_,hdu,?_,?_,?_⟩
  · intro j hj
    have hφj := (Calc.contDiffOn_iterate_partialV hs.2.1 j 0
      (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+j ≤ k by omega)))).continuousOn
    exact (hφj.sub (Ren227.taylorVPart_differentiable hDI k c hc j).continuousOn).congr (hn j hj)
  · intro j hj
    exact ((scalar_mixed_continuous hab hT hs hr hj).sub (htcont j hj)).congr (hm j hj)
  · intro u hu V hV i hi
    have hp := (Ode.contDiff_taylorPoly k (fun j => dc j u)).differentiable_iteratedDeriv i
      (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top i)) V
    have hpt : HasDerivWithinAt (fun v => Ren227.taylorVPart k dc i (u,v))
        (Ren227.taylorVPart k dc (i+1) (u,V)) (Icc 0 T) V := by
      simpa only [Ren227.taylorVPart_eq,iteratedDeriv_succ] using hp.hasDerivAt.hasDerivWithinAt
    rw [hm (i+1) (by omega) (u,V) ⟨hu,hV⟩]
    exact ((scalar_mixed_hasDeriv_v hab hT hs hr (by omega) hu hV).sub hpt).congr
      (fun v hv => hm i (by omega) (u,v) ⟨hu,hv⟩) (hm i (by omega) (u,V) ⟨hu,hV⟩)
  · intro u hu j hj
    have he : ∀ s ∈ Icc a b, ((partialV D)^[j] ψ) (s,0) = 0 := by
      intro s hs'
      rw [hn j hj ⟨hs',le_rfl,hT.le⟩]
      dsimp only
      rw [hjets s hs' j hj,Ren227.taylorVPart_zero k c hj s,sub_self]
    unfold Cm232.mixedV
    rw [derivWithin_congr he (he u hu)]
    simp
  · intro V hV j hj
    rw [hn j hj ⟨⟨hab.le,le_rfl⟩,hV⟩]
    dsimp only
    rw [Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) hs.2.1
        (fun v hv => show (b,v) ∈ D from ⟨⟨hab.le,le_rfl⟩,hv⟩) j
        (hs.2.2.2.2.1.of_le (by exact_mod_cast hj)) V hV,
      iteratedDerivWithin_congr hedge hV,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
        ((Ode.contDiff_taylorPoly k _).of_le (by simp)).contDiffAt hV,
      Ren227.taylorVPart_eq,sub_self]

end CriticalCollapse.ExtOwnerA
