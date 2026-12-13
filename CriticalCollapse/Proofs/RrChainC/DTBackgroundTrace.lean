module

public import CriticalCollapse.Proofs.RrChainC.DTTrace

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe DoubleNull

/-- Graph node STRIP2-DT (source L.1242, STRIP2-CLOSE §3.1): the
first two derivatives of the actual outgoing power-chart Jacobian.
Polynomial formulas are global, so no smoothness at V=0 is presumed. -/
theorem strip2Dt_powerJacobianJets (n : ℕ) (V : ℝ) :
    HasDerivAt (outgoingJacobian n)
      (-((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ)*(-V)^(2*n-2)) V ∧
    HasDerivAt
      (fun x : ℝ => -((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ)*(-x)^(2*n-2))
      (((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ)*((2*n-2 : ℕ) : ℝ)*(-V)^(2*n-3)) V := by
  constructor
  · convert (((hasDerivAt_id V).neg.pow (2*n-1)).const_mul ((2*n : ℕ) : ℝ)) using 1
    · rfl
    · simp only [Pi.neg_apply, id_eq, Nat.sub_sub]
      ring
  · convert (((hasDerivAt_id V).neg.pow (2*n-2)).const_mul
      (-((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ))) using 1
    · rfl
    · simp only [Pi.neg_apply, id_eq, Nat.sub_sub]
      ring

/-- Graph node STRIP2-DT (Definition 6.1, source L.1242): all three
outgoing jets of a source field in the actual integer power chart.
All partials and trace derivatives are within their stated domains;
the only chart premise is equality of undifferentiated source values.
This applies on the Region I interval missing from the Region II supplier. -/
theorem strip2Dt_backgroundPowerTrace {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {F : ℝ → ℝ} {u a b : ℝ} (n : ℕ)
    (hab : a < b) (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ 3 f S)
    (hmap : ∀ V ∈ Icc a b, (u,inverseOutgoingChart n V) ∈ S)
    (hdata : ∀ V ∈ Icc a b, F V = f (u,inverseOutgoingChart n V)) :
    let I := Icc a b
    let q := inverseOutgoingChart n
    let J := outgoingJacobian n
    let J1 := fun V : ℝ => -((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ)*(-V)^(2*n-2)
    let J2 := fun V : ℝ => ((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ)*
      ((2*n-2 : ℕ) : ℝ)*(-V)^(2*n-3)
    ∀ V ∈ I,
      derivWithin F I V = J V*partialV S f (u,q V) ∧
      derivWithin (derivWithin F I) I V =
        (J V)^2*partialV S (partialV S f) (u,q V)+J1 V*partialV S f (u,q V) ∧
      derivWithin (derivWithin (derivWithin F I) I) I V =
        (J V)^3*partialV S (partialV S (partialV S f)) (u,q V)+
        3*J V*J1 V*partialV S (partialV S f) (u,q V)+J2 V*partialV S f (u,q V) := by
  intro I q J J1 J2
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hf1 : ContDiffOn ℝ 2 (partialV S f) S := contDiffOn_partialV hf hS
  have hf2 : ContDiffOn ℝ 1 (partialV S (partialV S f)) S := contDiffOn_partialV hf1 hS
  have trace {g : ℝ × ℝ → ℝ} (hg : DifferentiableOn ℝ g S)
      {V : ℝ} (hV : V ∈ I) :
      HasDerivWithinAt (fun x => g (u,q x)) (J V*partialV S g (u,q V)) I V := by
    have hpath := (hasDerivAt_const V u).prodMk (inverseOutgoingChart_hasDerivAt n V)
    have H := (hg _ (hmap V hV)).hasFDerivWithinAt.comp_hasDerivWithinAt V
      hpath.hasDerivWithinAt hmap
    convert H using 1
    · rfl
    · change J V*((fderivWithin ℝ g S (u,q V)) (0,1)) =
        (fderivWithin ℝ g S (u,q V)) (0,J V)
      change J V • ((fderivWithin ℝ g S (u,q V)) (0,1)) = _
      rw [← map_smul]
      congr 1
      ext <;> simp
  have d0 {V : ℝ} (hV : V ∈ I) := trace (hf.differentiableOn (by norm_num)) hV
  have d1 {V : ℝ} (hV : V ∈ I) := trace (hf1.differentiableOn (by norm_num)) hV
  have d2 {V : ℝ} (hV : V ∈ I) := trace (hf2.differentiableOn (by norm_num)) hV
  have e1 : EqOn (derivWithin F I) (fun x => J x*partialV S f (u,q x)) I := by
    intro V hV
    rw [derivWithin_congr hdata (hdata V hV)]
    exact (d0 hV).derivWithin (hI V hV)
  have e2 : EqOn (derivWithin (derivWithin F I) I)
      (fun x => (J x)^2*partialV S (partialV S f) (u,q x)+J1 x*partialV S f (u,q x)) I := by
    intro V hV
    rw [derivWithin_congr e1 (e1 hV)]
    have H := ((strip2Dt_powerJacobianJets n V).1.hasDerivWithinAt.mul (d1 hV)).derivWithin (hI V hV)
    convert H using 1
    simp only [J,J1]
    ring
  intro V hV
  refine ⟨e1 hV,e2 hV,?_⟩
  rw [derivWithin_congr e2 (e2 hV)]
  have H := (((strip2Dt_powerJacobianJets n V).1.hasDerivWithinAt.pow 2).mul (d2 hV)).add
    ((strip2Dt_powerJacobianJets n V).2.hasDerivWithinAt.mul (d1 hV))
  have HH := H.derivWithin (hI V hV)
  convert HH using 1
  simp only [J,J1,J2,Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one]
  ring

/-- Graph node STRIP2-DT (source L.1242): the actual three chart
jets in the literal negative-V real-power convention of the source.
All coefficients, including the mixed third-order term, are retained. -/
theorem strip2Dt_backgroundNegativeTrace {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {F : ℝ → ℝ} {u a b : ℝ} (n : ℕ) (hn : 2 ≤ n)
    (hab : a < b) (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ 3 f S)
    (hmap : ∀ V ∈ Icc a b, (u,inverseOutgoingChart n V) ∈ S)
    (hdata : ∀ V ∈ Icc a b, F V = f (u,inverseOutgoingChart n V))
    {V : ℝ} (hV : V ∈ Icc a b) (hV0 : V < 0) :
    let I := Icc a b
    let q := inverseOutgoingChart n V
    let J := 2*(n : ℝ)*|V|^(2*(n : ℝ)-1)
    let A := 2*(n : ℝ)*(2*(n : ℝ)-1)*|V|^(2*(n : ℝ)-2)
    let B := 2*(n : ℝ)*(2*(n : ℝ)-1)*(2*(n : ℝ)-2)*|V|^(2*(n : ℝ)-3)
    derivWithin F I V = J*partialV S f (u,q) ∧
    derivWithin (derivWithin F I) I V = J^2*partialV S (partialV S f) (u,q)-A*partialV S f (u,q) ∧
    derivWithin (derivWithin (derivWithin F I) I) I V =
      J^3*partialV S (partialV S (partialV S f)) (u,q)-
      3*J*A*partialV S (partialV S f) (u,q)+B*partialV S f (u,q) := by
  dsimp only
  have H := strip2Dt_backgroundPowerTrace n hab hS hf hmap hdata V hV
  dsimp only at H
  have cast (k : ℕ) (hk : k ≤ 2*n) : ((2*n-k : ℕ) : ℝ) = 2*(n : ℝ)-(k : ℝ) := by
    rw [Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat]
  have hj := outgoingJacobian_sourceFormula n hV0
  rw [cast 1 (by omega)] at hj
  norm_num only [Nat.cast_one] at hj
  have e1 : -((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ)*(-V)^(2*n-2) =
      -(2*(n : ℝ)*(2*(n : ℝ)-1)*|V|^(2*(n : ℝ)-2)) := by
    rw [← Real.rpow_natCast,cast 2 (by omega),cast 1 (by omega),abs_of_neg hV0]
    push_cast
    ring
  have e2 : ((2*n : ℕ) : ℝ)*((2*n-1 : ℕ) : ℝ)*((2*n-2 : ℕ) : ℝ)*(-V)^(2*n-3) =
      2*(n : ℝ)*(2*(n : ℝ)-1)*(2*(n : ℝ)-2)*|V|^(2*(n : ℝ)-3) := by
    rw [← Real.rpow_natCast,cast 3 (by omega),cast 2 (by omega),cast 1 (by omega),abs_of_neg hV0]
    push_cast
    rfl
  rw [hj,e1,e2] at H
  simpa only [mul_neg,neg_mul,sub_eq_add_neg] using H

end CriticalCollapse.RrChainC
