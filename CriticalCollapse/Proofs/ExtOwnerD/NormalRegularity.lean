module

public import CriticalCollapse.Proofs.ExtOwnerD.JetCalculus

@[expose] public section
namespace CriticalCollapse.ExtOwnerD
open Set

/-- Normal C1 regularity in (F2),: f and
its V-slice derivative df are jointly continuous on the source product.
This is a regularity condition, with the derivative specified explicitly. -/
def NormalC1 (I J : Set ℝ) (f df : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn f (I ×ˢ J) ∧ ContinuousOn df (I ×ˢ J) ∧
    ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun V => f (p.1,V)) (df p) J p.2

/-- Graph node P52P-N: ordinary C1
fields have the joint normal regularity used in F2. -/
theorem normalC1_of_contDiffOn {I J : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (I ×ˢ J)) (hf : ContDiffOn ℝ 1 f (I ×ˢ J)) :
    NormalC1 I J f (partialV (I ×ˢ J) f) := by
  refine ⟨hf.continuousOn,(Calc.contDiffOn_partialV hD hf).continuousOn,?_⟩
  intro p hp
  exact Calc.hasDerivWithinAt_slice_partialV hp.1 (hf.differentiableOn one_ne_zero p hp)

/-- Graph node P52P-N: normal
regularity is local to equality of the fields and derivative fields. -/
theorem NormalC1.congr {I J : Set ℝ} {f df g dg : ℝ × ℝ → ℝ}
    (hf : NormalC1 I J f df) (he : EqOn g f (I ×ˢ J)) (hde : EqOn dg df (I ×ˢ J)) :
    NormalC1 I J g dg := by
  refine ⟨hf.1.congr he,hf.2.1.congr hde,?_⟩
  intro p hp
  rw [hde hp]
  exact (hf.2.2 p hp).congr (fun V hV => he ⟨hp.1,hV⟩) (he hp)

/-- Graph node P52P-N: the product
rule preserves the joint normal regularity. -/
theorem NormalC1.mul {I J : Set ℝ} {f df g dg : ℝ × ℝ → ℝ}
    (hf : NormalC1 I J f df) (hg : NormalC1 I J g dg) :
    NormalC1 I J (fun p => f p*g p) (fun p => df p*g p+f p*dg p) :=
  ⟨hf.1.mul hg.1,(hf.2.1.mul hg.1).add (hf.1.mul hg.2.1),
    fun p hp => (hf.2.2 p hp).mul (hg.2.2 p hp)⟩

/-- Graph node P52P-N: sums preserve
joint normal regularity, including one-sided endpoints. -/
theorem NormalC1.add {I J : Set ℝ} {f df g dg : ℝ × ℝ → ℝ}
    (hf : NormalC1 I J f df) (hg : NormalC1 I J g dg) :
    NormalC1 I J (fun p => f p+g p) (fun p => df p+dg p) :=
  ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,fun p hp => (hf.2.2 p hp).add (hg.2.2 p hp)⟩

/-- Graph node P52P-N: subtraction
preserves the joint normal regularity of F2. -/
theorem NormalC1.sub {I J : Set ℝ} {f df g dg : ℝ × ℝ → ℝ}
    (hf : NormalC1 I J f df) (hg : NormalC1 I J g dg) :
    NormalC1 I J (fun p => f p-g p) (fun p => df p-dg p) :=
  ⟨hf.1.sub hg.1,hf.2.1.sub hg.2.1,fun p hp => (hf.2.2 p hp).sub (hg.2.2 p hp)⟩

/-- Graph node P52P-N: constant
multiplication preserves joint normal regularity. -/
theorem NormalC1.const_mul {I J : Set ℝ} {f df : ℝ × ℝ → ℝ}
    (hf : NormalC1 I J f df) (c : ℝ) :
    NormalC1 I J (fun p => c*f p) (fun p => c*df p) :=
  ⟨continuousOn_const.mul hf.1,continuousOn_const.mul hf.2.1,
    fun p hp => (hf.2.2 p hp).const_mul c⟩

/-- Graph node P52P-N: finite
Leibniz sums retain jointly continuous normal derivatives. -/
theorem normalC1_sum {ι : Type*} (s : Finset ι) {I J : Set ℝ}
    {f df : ι → ℝ × ℝ → ℝ} (hf : ∀ i ∈ s, NormalC1 I J (f i) (df i)) :
    NormalC1 I J (fun p => ∑ i ∈ s, f i p) (fun p => ∑ i ∈ s, df i p) := by
  refine ⟨continuousOn_finsetSum _ (fun i hi => (hf i hi).1),
    continuousOn_finsetSum _ (fun i hi => (hf i hi).2.1),?_⟩
  intro p hp
  exact HasDerivWithinAt.fun_sum (fun i hi => (hf i hi).2.2 p hp)

/-- Graph node P52P-N: inverses of
nonvanishing normal C1 fields have jointly continuous normal derivatives. -/
theorem NormalC1.inv {I J : Set ℝ} {f df : ℝ × ℝ → ℝ}
    (hf : NormalC1 I J f df) (hn : ∀ p ∈ I ×ˢ J, f p ≠ 0) :
    NormalC1 I J (fun p => (f p)⁻¹) (fun p => -df p/(f p)^2) := by
  refine ⟨hf.1.inv₀ hn,hf.2.1.neg.div (hf.1.pow 2) (fun p hp => pow_ne_zero 2 (hn p hp)),?_⟩
  intro p hp
  exact (hf.2.2 p hp).inv (hn p hp)

/-- Graph node P52P-N: the ingoing
trace of a continuous field is constant along each V slice. -/
theorem normalC1_bottom {I J : Set ℝ} {f : ℝ × ℝ → ℝ} (h0 : (0:ℝ) ∈ J)
    (hf : ContinuousOn f (I ×ˢ J)) :
    NormalC1 I J (fun p => f (p.1,0)) (fun _ => 0) := by
  refine ⟨hf.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => (p.1,(0:ℝ))) (I ×ˢ J)) (fun p hp => ⟨hp.1,h0⟩),continuousOn_const,?_⟩
  intro p hp
  change HasDerivWithinAt (fun _ : ℝ => f (p.1,0)) 0 J p.2
  exact hasDerivWithinAt_const p.2 J (f (p.1,0))

/-- Graph node P52P-N, F2: all lower
mixed scalar jets have the next mixed jet as continuous normal derivative.
This includes the highest mixed jet as derivative, without asserting a
Frechet derivative of the highest field. -/
theorem scalar_mixed_normalC1 {k i : ℕ} {Λ : ℝ} {I J : Set ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) (hi : i+1 ≤ k) :
    NormalC1 I J (Cm232.mixedV I (I ×ˢ J) i φ)
      (Cm232.mixedV I (I ×ˢ J) (i+1) φ) := by
  let D := I ×ˢ J
  have hIU := Calc.uniqueDiffOn_of_ordConnected hI hIn
  have hcl := Cm232.product_subset_closure_interior hI hJ hIn hJn
  have hsrc := (Bnc04b.auxiliarySources hs hrpos).1
  have hM := P51x289.p51e3Mix hI hJ hIn hJn hs hrpos
  have he (j : ℕ) (hj : j+1 ≤ k) : EqOn
      (Cm232.mixedV I D (j+1) φ) ((partialV D)^[j] (Ode4.bn08PhiSource D r φ)) D := by
    intro p hp
    exact Cm232.scalar_mixed hI hJ hIn hJn hs hrpos hj hp
  cases i with
  | zero =>
    have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
    have hU := normalC1_of_contDiffOn hs.2.1 (Calc.contDiffOn_partialU hs.2.1 hφ2)
    apply hU.congr
    · intro p hp
      exact Cm232.mixedV_eq_partialU hIU hs.2.1 (hφ2.of_le (by norm_num)) hp
    · intro p hp
      rw [he 0 (by have := hs.1; omega) hp]
      have hh := Calc.partialV_partialU_comm hs.2.1 hcl hφ2 hp
      have hbase := (Bnc04b.auxiliarySources hs hrpos).2.2.2.1 hp
      exact (hh.trans hbase).symm
  | succ i =>
    have hreg : ContDiffOn ℝ 1 ((partialV D)^[i] (Ode4.bn08PhiSource D r φ)) D :=
      Calc.contDiffOn_iterate_partialV hs.2.1 i 1 (hsrc.of_le (by norm_cast; omega))
    have hN := normalC1_of_contDiffOn hs.2.1 hreg
    apply hN.congr (he i (by omega))
    intro p hp
    rw [he (i+1) (by omega) hp]
    simp only [Function.iterate_succ_apply']
    rfl

end CriticalCollapse.ExtOwnerD
