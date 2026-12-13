module

public import CriticalCollapse.Proofs.Mg155.EqMass
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.Cont180

open Set

section Calculus

variable {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- `∂_u (h ∘ f) = h'(f) ∂_u f` for a scalar function with derivative at `f p`. -/
lemma partialU_comp_real {h : ℝ → ℝ} {h' : ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hh : HasDerivAt h h' (f p)) (hf : DifferentiableWithinAt ℝ f D p) :
    partialU D (fun q => h (f q)) p = h' * partialU D f p := by
  have hc := hh.comp_hasFDerivWithinAt p hf.hasFDerivWithinAt
  rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt (f := fun q => h (f q)) hc hD]
  simp [partialU]

/-- `∂_v (h ∘ f) = h'(f) ∂_v f` for a scalar function with derivative at `f p`. -/
lemma partialV_comp_real {h : ℝ → ℝ} {h' : ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (hh : HasDerivAt h h' (f p)) (hf : DifferentiableWithinAt ℝ f D p) :
    partialV D (fun q => h (f q)) p = h' * partialV D f p := by
  have hc := hh.comp_hasFDerivWithinAt p hf.hasFDerivWithinAt
  rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt (f := fun q => h (f q)) hc hD]
  simp [partialV]

lemma partialU_inv' (hD : UniqueDiffWithinAt ℝ D p) (hne : f p ≠ 0)
    (hf : DifferentiableWithinAt ℝ f D p) :
    partialU D (fun q => (f q)⁻¹) p = -((f p) ^ 2)⁻¹ * partialU D f p :=
  partialU_comp_real (h := fun x => x⁻¹) hD (hasDerivAt_inv hne) hf

lemma partialV_inv' (hD : UniqueDiffWithinAt ℝ D p) (hne : f p ≠ 0)
    (hf : DifferentiableWithinAt ℝ f D p) :
    partialV D (fun q => (f q)⁻¹) p = -((f p) ^ 2)⁻¹ * partialV D f p :=
  partialV_comp_real (h := fun x => x⁻¹) hD (hasDerivAt_inv hne) hf

end Calculus

section Transport

/-- The Bondi chart map `Φ(u,v) = (c(u), r(u,v))`. -/
def chartMap (c : ℝ → ℝ) (r : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ := fun q => (c q.1, r q)

/-- Chain rule for the Bondi chart map: if `F ∘ Φ = G` on `S`, then the null partials of `G`
within `S` are the transported partials of `F` within `Φ '' S`. -/
theorem transport_chain {S : Set (ℝ × ℝ)} {r F G : ℝ × ℝ → ℝ} {c : ℝ → ℝ} {I : Set ℝ}
    {c' : ℝ} (hS : UniqueDiffOn ℝ S) {p : ℝ × ℝ} (hp : p ∈ S)
    (hmaps : MapsTo Prod.fst S I) (hc : HasDerivWithinAt c c' I p.1)
    (hr : DifferentiableWithinAt ℝ r S p)
    (hF : DifferentiableWithinAt ℝ F (chartMap c r '' S) (chartMap c r p))
    (hFG : EqOn (fun q => F (chartMap c r q)) G S) :
    partialV S G p = partialV (chartMap c r '' S) F (chartMap c r p) * partialV S r p ∧
    partialU S G p = c' * partialU (chartMap c r '' S) F (chartMap c r p) +
      partialV (chartMap c r '' S) F (chartMap c r p) * partialU S r p := by
  have hB : HasFDerivWithinAt (chartMap c r)
      ((c' • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderivWithin ℝ r S p)) S p :=
    (hc.comp_hasFDerivWithinAt p (hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := S)) hmaps).prodMk
      hr.hasFDerivWithinAt
  have hcomp := hF.hasFDerivWithinAt.comp p hB (fun q hq => mem_image_of_mem _ hq)
  have hG : HasFDerivWithinAt G _ S p :=
    hcomp.congr (fun y hy => (hFG hy).symm) (hFG hp).symm
  have he := hG.fderivWithin (hS p hp)
  constructor
  · unfold partialV
    rw [he]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [Calc.clm_prod_decomp (fderivWithin ℝ F (chartMap c r '' S) (chartMap c r p))]
    simp [mul_comm]
  · unfold partialU
    rw [he]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    rw [Calc.clm_prod_decomp (fderivWithin ℝ F (chartMap c r '' S) (chartMap c r p))]
    simp [partialV, mul_comm]

end Transport

end CriticalCollapse.Cont180
