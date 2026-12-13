module

public import CriticalCollapse.Proofs.GtCt14c.Step4Lapse

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b

/-- Graph node GT-CT-14 (proof L.355–362): differentiation in either coordinate preserves
within-domain classical regularity with one fewer derivative. -/
theorem pd_contDiffOn {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {n : ℕ}
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f D) (d : Bool) :
    ContDiffOn ℝ n (pd D d f) D := by
  cases d
  · exact Calc.contDiffOn_partialV hu hf
  · exact Calc.contDiffOn_partialU hu hf

/-- Graph node GT-CT-14 (proof L.355–362): product rule for within-domain partials. -/
theorem pd_mul {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g D) (d : Bool) {p : ℝ × ℝ}
    (hp : p ∈ D) : pd D d (fun q => f q * g q) p =
      pd D d f p * g p + f p * pd D d g p := by
  have h := ((hf p hp).hasFDerivWithinAt.mul (hg p hp).hasFDerivWithinAt).fderivWithin (hu p hp)
  change fderivWithin ℝ (fun q => f q * g q) D p = _ at h
  cases d <;> simp [pd, partialU, partialV, h, mul_comm, add_comm]

/-- Graph node GT-CT-14 (proof L.355–362): exponential rule for within-domain partials. -/
theorem pd_exp {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D) (d : Bool) {p : ℝ × ℝ} (hp : p ∈ D) :
    pd D d (fun q => Real.exp (f q)) p = Real.exp (f p) * pd D d f p := by
  have h := (hf p hp).hasFDerivWithinAt.exp.fderivWithin (hu p hp)
  cases d <;> simp [pd, partialU, partialV, h]

/-- Graph node GT-CT-14 (proof L.355–362): sum rule for within-domain partials. -/
theorem pd_add {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f g : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g D) (d : Bool) :
    EqOn (pd D d (fun q => f q + g q)) (fun q => pd D d f q + pd D d g q) D := by
  cases d
  · exact partialV_add hu hf hg
  · exact partialU_add hu hf hg

/-- Graph node GT-CT-14 (proof L.355–362): constant multiple rule for within-domain partials. -/
theorem pd_const_mul {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D) (c : ℝ) (d : Bool) :
    EqOn (pd D d (fun q => c * f q)) (fun q => c * pd D d f q) D := by
  cases d
  · exact partialV_const_mul hu hf c
  · exact partialU_const_mul hu hf c

end CriticalCollapse.GtCt14
