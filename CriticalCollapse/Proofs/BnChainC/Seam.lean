module

public import CriticalCollapse.Proofs.Ode2.BN08Transport
public import CriticalCollapse.Proofs.Calc.Paste

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set

/-- Graph node BNC09-10, scalar jump propagation
: on a closed segment off the centre, the
regular equation 2 r J' = a J and one zero initial jump imply J=0
everywhere, including the incoming endpoint. -/
theorem bnc0910_scalar_jump {lo hi τ : ℝ} {r a jump djump : ℝ → ℝ}
    (hr : ContinuousOn r (Icc lo hi)) (ha : ContinuousOn a (Icc lo hi))
    (hpos : ∀ t ∈ Icc lo hi, 0 < r t) (hτ : τ ∈ Icc lo hi)
    (hd : ∀ t ∈ Icc lo hi, HasDerivWithinAt jump (djump t) (Icc lo hi) t)
    (heq : ∀ t ∈ Icc lo hi, 2*r t*djump t=a t*jump t)
    (hinit : jump τ=0) : EqOn jump (fun _ => 0) (Icc lo hi) := by
  have hc : ContinuousOn (fun t => a t/(2*r t)) (Icc lo hi) :=
    ha.div (continuousOn_const.mul hr) (fun t ht => by have := hpos t ht; positivity)
  let A : ℝ → ℝ →L[ℝ] ℝ := fun t => (a t/(2*r t)) • ContinuousLinearMap.id ℝ ℝ
  have hA : ContinuousOn A (Icc lo hi) := hc.smul continuousOn_const
  apply Ext.linearODE_unique (b := fun _ => 0) hA hτ (y := jump) (z := fun _ => 0)
  · intro t ht
    have hne : 2*r t ≠ 0 := by have := hpos t ht; positivity
    have hdiv : djump t=a t/(2*r t)*jump t := by
      field_simp [hne, (hpos t ht).ne']
      nlinarith [heq t ht]
    simpa only [A,smul_apply,ContinuousLinearMap.id_apply,
      smul_eq_mul,add_zero,← hdiv] using hd t ht
  · intro t _
    simpa only [map_zero,zero_add] using hasDerivWithinAt_const t (Icc lo hi) (0 : ℝ)
  · exact hinit

/-- Graph node BNC09-10, triangular induction
: once lower jumps vanish, each subsequent
regular homogeneous transport equation has zero source. This lemma
implements the stated induction order without assuming a higher jump
already vanishes. The actual PDE-to-jump identities are separate. -/
theorem bnc0910_triangular_jumps {lo hi τ : ℝ} {N : ℕ}
    {α : ℕ → ℝ → ℝ} {β : ℕ → ℕ → ℝ → ℝ} {jump : ℕ → ℝ → ℝ}
    (hτ : τ ∈ Icc lo hi)
    (hα : ∀ j < N, ContinuousOn (α j) (Icc lo hi))
    (hd : ∀ j < N, ∀ t ∈ Icc lo hi,
      HasDerivWithinAt (jump j)
        (α j t*jump j t+∑ i ∈ Finset.range j, β j i t*jump i t) (Icc lo hi) t)
    (hinit : ∀ j < N, jump j τ=0) :
    ∀ j < N, EqOn (jump j) (fun _ => 0) (Icc lo hi) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hsource : ∀ t ∈ Icc lo hi,
        (∑ i ∈ Finset.range j, β j i t*jump i t)=0 := by
      intro t ht
      apply Finset.sum_eq_zero
      intro i hi
      rw [ih i (Finset.mem_range.mp hi) (lt_trans (Finset.mem_range.mp hi) hj) ht,mul_zero]
    have hA : ContinuousOn (fun t => α j t • ContinuousLinearMap.id ℝ ℝ) (Icc lo hi) :=
      (hα j hj).smul continuousOn_const
    apply Ext.linearODE_unique (b := fun _ => 0) hA hτ (y := jump j) (z := fun _ => 0)
    · intro t ht
      simpa only [hsource t ht,smul_apply,
        ContinuousLinearMap.id_apply,smul_eq_mul] using hd j hj t ht
    · intro t _
      simpa only [map_zero,zero_add] using hasDerivWithinAt_const t (Icc lo hi) (0 : ℝ)
    · exact hinit j hj

/-- Graph node BNC09-10, final pasting step:
matching normal scalar/log-lapse jets through order three and radius
jets through order four imply the full classical regularity across
the translated ingoing ray, also at the endpoints of the u-interval.
The source's one-sided regularity is ContDiffOn on the two pieces. -/
theorem bnc0910_paste {I : Set ℝ} (hI : I.OrdConnected) (hInt : I.Nontrivial)
    {a b : ℝ} {φ ω r : ℝ × ℝ → ℝ}
    (hφL : ContDiffOn ℝ 3 φ (I ×ˢ Ioc a 0))
    (hφR : ContDiffOn ℝ 3 φ (I ×ˢ Ico 0 b))
    (hωL : ContDiffOn ℝ 3 ω (I ×ˢ Ioc a 0))
    (hωR : ContDiffOn ℝ 3 ω (I ×ˢ Ico 0 b))
    (hrL : ContDiffOn ℝ 4 r (I ×ˢ Ioc a 0))
    (hrR : ContDiffOn ℝ 4 r (I ×ˢ Ico 0 b))
    (hφ : ∀ j ≤ 3, ∀ u ∈ I,
      ((partialV (I ×ˢ Ioc a 0))^[j] φ) (u,0)=
        ((partialV (I ×ˢ Ico 0 b))^[j] φ) (u,0))
    (hω : ∀ j ≤ 3, ∀ u ∈ I,
      ((partialV (I ×ˢ Ioc a 0))^[j] ω) (u,0)=
        ((partialV (I ×ˢ Ico 0 b))^[j] ω) (u,0))
    (hr : ∀ j ≤ 4, ∀ u ∈ I,
      ((partialV (I ×ˢ Ioc a 0))^[j] r) (u,0)=
        ((partialV (I ×ˢ Ico 0 b))^[j] r) (u,0)) :
    ContDiffOn ℝ 3 φ (I ×ˢ Ioo a b) ∧
      ContDiffOn ℝ 3 ω (I ×ˢ Ioo a b) ∧
      ContDiffOn ℝ 4 r (I ×ˢ Ioo a b) ∧
      ContDiffOn ℝ 3 (fun p => Real.exp (ω p)) (I ×ˢ Ioo a b) := by
  have hf := Calc.b0Paste_contDiffOn hI hInt 3 hφL hφR hφ
  have hw := Calc.b0Paste_contDiffOn hI hInt 3 hωL hωR hω
  have hr := Calc.b0Paste_contDiffOn hI hInt 4 hrL hrR hr
  exact ⟨hf,hw,hr,hw.exp⟩

end CriticalCollapse.BnChainC
