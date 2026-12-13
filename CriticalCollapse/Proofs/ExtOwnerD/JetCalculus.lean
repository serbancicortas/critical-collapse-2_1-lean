module

public import CriticalCollapse.Proofs.ExtOwnerD.RestrictedEquations

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- The lower-order part of the Leibniz convolution in the boundary
transport systems,. Splitting off index zero
leaves only positive derivatives of the first factor. -/
noncomputable def jetTail (n : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (n.choose (j+1):ℝ)*f (j+1)*g (n-(j+1))

/-- Graph node P52P-JET: the exact
principal term and lower-jet remainder of the Leibniz polynomial. -/
theorem jetProduct_split (n : ℕ) (f g : ℕ → ℝ) :
    Bnc04b.auxiliaryJetProduct n f g = f 0*g n+jetTail n f g := by
  unfold Bnc04b.auxiliaryJetProduct jetTail
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero]
  ring

/-- Graph node P52P-JET: the highest
lapse jet is affine in the highest logarithmic lapse jet, with a remainder
involving only lower jets. This is an identity of within-domain derivatives. -/
theorem lapse_jet_triangular {k n : ℕ} {I J : Set ℝ} {Ω2 : ℝ × ℝ → ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hΩ : ContDiffOn ℝ k Ω2 (I ×ˢ J))
    (hpos : ∀ p ∈ I ×ˢ J, 0 < Ω2 p) (hn : n+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let jet := fun f i => ((partialV (I ×ˢ J))^[i] f) p
    jet Ω2 (n+1) = Ω2 p*jet (fun q => Real.log (Ω2 q)) (n+1) +
      jetTail n (jet Ω2) (fun i => jet (fun q => Real.log (Ω2 q)) (i+1)) := by
  let D := I ×ˢ J
  let ω := fun q => Real.log (Ω2 q)
  have hΩ' : ContDiffOn ℝ (n+1:ℕ) Ω2 D := hΩ.of_le (by exact_mod_cast hn)
  have hω : ContDiffOn ℝ (n+1:ℕ) ω D := hΩ'.log (fun q hq => (hpos q hq).ne')
  have he : EqOn (partialV D Ω2) (fun q => Ω2 q*partialV D ω q) D := by
    intro q hq
    have hh := GT03.partialV_log (hD q hq)
      (hΩ'.differentiableOn (by simp) q hq) (hpos q hq).ne'
    dsimp only [ω] at hh ⊢
    rw [hh]
    field_simp [(hpos q hq).ne']
    rfl
  dsimp only
  rw [Function.iterate_succ_apply,Calc.iterate_partialV_congr n he hp,
    Bnc04b.auxiliaryNormal_product hJ hJn hD
      (hΩ'.of_le (by norm_cast; omega)) (Calc.contDiffOn_partialV hD hω) hp,
    jetProduct_split]
  simp only [Function.iterate_zero_apply,Function.iterate_succ_apply,ω]

/-- Graph node P52P-JET: every
boundary normal jet is C1 as a function of u, including top-order jets.
The extra top derivative is supplied by the PDE and Schwarz–Peano. -/
theorem boundary_jets_contDiffOn {k : ℕ} {Λ : ℝ} {I J : Set ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) {v : ℝ} (hv : v ∈ J) :
    (∀ j ≤ k, ContDiffOn ℝ 1 (fun u => ((partialV (I ×ˢ J))^[j] φ) (u,v)) I) ∧
    (∀ j ≤ k, ContDiffOn ℝ 1 (fun u => ((partialV (I ×ˢ J))^[j]
      (fun p => Real.log (Ω2 p))) (u,v)) I) ∧
    (∀ j ≤ k+1, ContDiffOn ℝ 1 (fun u => ((partialV (I ×ˢ J))^[j] r) (u,v)) I) := by
  let D := I ×ˢ J
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have hM := P51x289.p51e3Mix hI hJ hIn hJn hs hrpos
  have hsrc := Bnc04b.auxiliarySources hs hrpos
  have hω : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) D :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have base {l : ℕ} {f : ℝ × ℝ → ℝ} (hl : 1 ≤ l) (hf : ContDiffOn ℝ l f D) :
      ContDiffOn ℝ 1 (fun u => f (u,v)) I :=
    (hf.of_le (by exact_mod_cast hl)).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun u hu => ⟨hu,hv⟩)
  have step {f H : ℝ × ℝ → ℝ} {i : ℕ}
      (hH : ContDiffOn ℝ i H D)
      (hd : ∀ u ∈ I, HasDerivWithinAt (fun u => ((partialV D)^[i+1] f) (u,v))
        (((partialV D)^[i] H) (u,v)) I u) :
      ContDiffOn ℝ 1 (fun u => ((partialV D)^[i+1] f) (u,v)) I := by
    apply (contDiffOn_one_iff_derivWithin hIU).mpr
    constructor
    · intro u hu
      exact (hd u hu).differentiableWithinAt
    · have hc := (Calc.contDiffOn_iterate_partialV hs.2.1 i 0 (by simpa using hH : ContDiffOn ℝ (0+i:ℕ) H D)).continuousOn
      have hc' := hc.comp (by fun_prop : ContinuousOn (fun u : ℝ => (u,v)) I)
        (fun u hu => ⟨hu,hv⟩)
      apply hc'.congr
      intro u hu
      exact (hd u hu).derivWithin (hIU u hu)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    cases j with
    | zero => exact base (by have := hs.1; omega) hs.2.2.2.2.1
    | succ i =>
      exact step (i := i) (hsrc.1.of_le (by norm_cast; omega))
        (fun u hu => (hM.1 (i+1) (by omega) hj (u,v) ⟨hu,hv⟩).1)
  · intro j hj
    cases j with
    | zero => exact base (by have := hs.1; omega) hω
    | succ i =>
      exact step (i := i) (hsrc.2.1.of_le (by norm_cast; omega))
        (fun u hu => (hM.1 (i+1) (by omega) hj (u,v) ⟨hu,hv⟩).2)
  · intro j hj
    cases j with
    | zero => exact base (by omega) hs.2.2.2.1
    | succ i =>
      exact step (i := i) (hsrc.2.2.1.of_le (by norm_cast; omega))
        (fun u hu => hM.2.1 (i+1) (by omega) hj (u,v) ⟨hu,hv⟩)

end CriticalCollapse.ExtOwnerD
