module

public import CriticalCollapse.Proofs.Ren227.Main
public import CriticalCollapse.Proofs.Bt233.Edges
public import CriticalCollapse.Proofs.P51x289.Bootstrap
public import CriticalCollapse.Proofs.P51x289.Background

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set

/-- Graph node P:main-proposition-exterior-region#difference-bootstrap-setup
(source L2177–2179,L2204): the vanishing scalar normal jets imply
vanishing of their incoming slice derivatives along the entire bottom.
No regularity beyond the source vanishing identities is required. -/
theorem difference_mixed_bottom_zero {a b T : ℝ} {k : ℕ} {Φ : ℝ × ℝ → ℝ}
    (hzero : ∀ u ∈ Icc a b, ∀ j ≤ k,
      ((partialV (Icc a b ×ˢ Icc 0 T))^[j] Φ) (u,0) = 0) :
    ∀ u ∈ Icc a b, ∀ j ≤ k,
      Cm232.mixedV (Icc a b) (Icc a b ×ˢ Icc 0 T) j Φ (u,0) = 0 := by
  intro u hu j hj
  unfold Cm232.mixedV
  rw [derivWithin_congr (fun s hs => hzero s hs j hj) (hzero u hu j hj)]
  exact congrFun (derivWithin_const (Icc a b) (0:ℝ)) u

/-- Graph node P:main-proposition-exterior-region#difference-bootstrap-setup
(source L2181–2183,L2204): the outgoing scalar difference jets equal
the delta renormalized scalar jets, including the top normal derivative.
Only one u derivative of every background Taylor coefficient is needed;
no joint Ck regularity of the Taylor field is assumed. -/
theorem difference_outgoing_renormalized_jets {a b T : ℝ} {k : ℕ}
    {B : Set (ℝ × ℝ)} {φb φδ Φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hT : 0 < T)
    (hφδ : ContDiffOn ℝ k φδ (Icc a b ×ˢ Icc 0 T))
    (hΦ : ContDiffOn ℝ k Φ (Icc a b ×ˢ Icc 0 T))
    (hc : ∀ j ≤ k, DifferentiableOn ℝ
      (fun u => ((partialV B)^[j] φb) (u,0)) (Icc a b))
    (hedge : ∀ V ∈ Icc 0 T,
      Φ (b,V) = Ren227.renormalizedScalarField k B φb φδ (b,V)) :
    ∀ V ∈ Icc 0 T, ∀ j ≤ k,
      ((partialV (Icc a b ×ˢ Icc 0 T))^[j] Φ) (b,V) =
        ((partialV (Icc a b ×ˢ Icc 0 T))^[j]
          (Ren227.renormalizedScalarField k B φb φδ)) (b,V) := by
  let D := Icc a b ×ˢ Icc 0 T
  let c := fun j u => ((partialV B)^[j] φb) (u,0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1,mem_univ _⟩
  have heq : Ren227.renormalizedScalarField k B φb φδ =
      fun p => φδ p-Ren227.taylorVPart k c 0 p := by
    funext p
    rw [Ren227.taylorVPart_eq]
    rfl
  have htrace (V : ℝ) (hV : V ∈ Icc 0 T) : (b,V) ∈ D := ⟨⟨hab.le,le_rfl⟩,hV⟩
  have hφedge : ContDiffOn ℝ k (fun V => φδ (b,V)) (Icc 0 T) :=
    hφδ.comp (contDiffOn_const.prodMk contDiffOn_id) htrace
  have hpoly : ContDiff ℝ k (Ode.taylorPoly k (fun j => c j b)) :=
    (Ode.contDiff_taylorPoly k _).of_le (by simp)
  have he : EqOn (fun V => Φ (b,V))
      (fun V => φδ (b,V)-Ode.taylorPoly k (fun j => c j b) V) (Icc 0 T) := hedge
  intro V hV j hj
  rw [heq,Ren227.iterate_partialV_sub_taylor hDI hD hφδ c hc hj (htrace V hV),
    Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) hD htrace j
      (hΦ.of_le (by exact_mod_cast hj)) V hV,
    iteratedDerivWithin_congr he hV]
  have hsub := iteratedDerivWithin_sub hV (uniqueDiffOn_Icc hT)
    ((hφedge.of_le (by exact_mod_cast hj)) V hV)
    ((hpoly.of_le (by exact_mod_cast hj)).contDiffOn V hV)
  change iteratedDerivWithin j ((fun V => φδ (b,V))-Ode.taylorPoly k (fun j => c j b)) (Icc 0 T) V = _
  rw [hsub,← Bt233.iterate_partialV_trace (uniqueDiffOn_Icc hT) hD htrace j
      (hφδ.of_le (by exact_mod_cast hj)) V hV,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT)
      ((hpoly.of_le (by exact_mod_cast hj)).contDiffAt) hV]
  dsimp only
  rw [Ren227.taylorVPart_eq]

/-- Graph node P:main-proposition-exterior-region#difference-bootstrap-setup
(source H0,H3,H4,L2181–2183): the source background gives one classical
u derivative of every Taylor coefficient, including the highest one.
The top derivative is the explicit H0/F2 trace carried by the background. -/
theorem background_scalar_coefficients {n k : ℕ} {Λ κ C_H a ε : ℝ}
    (hε : 0 < ε) (b : P51x289.ExteriorBackground k n Λ κ C_H a) :
    ∀ j ≤ k, DifferentiableOn ℝ
      (fun u => ((partialV b.domain)^[j] b.scalar) (u,0)) (Icc a (-ε)) := by
  have hsub : Icc a (-ε) ⊆ Ico a 0 :=
    fun u hu => ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
  intro j hj
  by_cases hje : j = k
  · subst j
    intro u hu
    exact ((b.scalar_top u (hsub hu)).mono hsub).differentiableWithinAt
  · have hf : ContDiffOn ℝ 1 ((partialV b.domain)^[j] b.scalar) b.domain :=
      Calc.contDiffOn_iterate_partialV b.solution.2.1 j 1
        (b.solution.2.2.2.2.1.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))
    exact (hf.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun u hu => b.cone u (hsub hu))).differentiableOn one_ne_zero

end CriticalCollapse.ExtOwnerB
