module

public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.BdBondi.Identities

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set DoubleNull BdBondi

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
qualitative chart-transfer component (RIIE1-CLOSE section 3.2): the full
frozen C^k solution carrier transfers in both directions through the
actual negative power coordinate, with the explicit transformed lapse.
This supplies no quantitative weighted estimate and does not construct
the physical solution. -/
theorem negativePowerChart_solution_iff {p Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hp : 0 < p) (hD : ∀ q ∈ D, q.2 < 0) (k : ℕ) :
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart p q.2)) '' D
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart p⁻¹ q.2)
    let Ω' := fun q => Ω (w q)/(p*(-(w q).2)^(p-1))
    IsDoubleNullSolution k Λ E Ω' (r ∘ w) (φ ∘ w) ↔
      IsDoubleNullSolution k Λ D Ω r φ := by
  intro E w Ω'
  have R := negativePowerChart_nullReparam hp hD (k+1)
  apply isDoubleNullSolution_reparam_iff R
  · intro q hq
    simp only [Function.comp_apply,w,id_eq,negativePowerChart_inverse hp.ne' (hD q hq)]
  · intro q hq
    simp only [Function.comp_apply,w,id_eq,negativePowerChart_inverse hp.ne' (hD q hq)]
  · intro q hq
    have hd : derivWithin (negativePowerChart p) (Iio 0) q.2 = p*(-q.2)^(p-1) :=
      (negativePowerChart_hasDerivAt (hD q hq)).hasDerivWithinAt.derivWithin
        (R.hg.uniqueDiffOn q.2 (hD q hq))
    simp only [Ω',w,id_eq,negativePowerChart_inverse hp.ne' (hD q hq),hd]
    simp

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
physical derivative-domain component: both frozen partials on the actual
image follow from the source chain rule, including closed domain edges.
The reciprocal power Jacobian is proved from the explicit inverse. -/
theorem negativePowerChart_partials {p : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hp : 0 < p) (hD : ∀ q ∈ D, q.2 < 0) (hU : UniqueDiffOn ℝ D)
    (hq : q ∈ D) (hf : DifferentiableWithinAt ℝ f D q) :
    let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart p z.2)) '' D
    let w := fun z : ℝ × ℝ => (z.1,negativePowerChart p⁻¹ z.2)
    partialU E (f ∘ w) (q.1,negativePowerChart p q.2) = partialU D f q ∧
    partialV E (f ∘ w) (q.1,negativePowerChart p q.2) =
      (p*(-q.2)^(p-1))⁻¹*partialV D f q := by
  intro E w
  have R := negativePowerChart_nullReparam hp hD 2
  have hE : UniqueDiffOn ℝ E := R.uniqueDiffOn_image (by norm_num) hU
  have hqE : (q.1,negativePowerChart p q.2) ∈ E := mem_image_of_mem _ hq
  have hf' : DifferentiableWithinAt ℝ f D
      (id q.1,negativePowerChart p⁻¹ (negativePowerChart p q.2)) := by
    simpa only [id_eq,negativePowerChart_inverse hp.ne' (hD q hq)] using hf
  have H := ((partials_of_reparam R (by norm_num) hE hqE).1 hf').2
  have hd : derivWithin (negativePowerChart p) (Iio 0) q.2 = p*(-q.2)^(p-1) :=
    (negativePowerChart_hasDerivAt (hD q hq)).hasDerivWithinAt.derivWithin
      (R.hg.uniqueDiffOn _ (hD q hq))
  have hi : derivWithin (negativePowerChart p⁻¹) (Iio 0)
      (negativePowerChart p q.2) = (p*(-q.2)^(p-1))⁻¹ := by
    rw [← hd]
    exact eq_inv_of_mul_eq_one_left (R.hg.derivWithin_inv_mul (by norm_num) (hD q hq))
  simpa only [E,Function.comp_def,w,id_eq,Prod.eta,
    negativePowerChart_inverse hp.ne' (hD q hq),hi,derivWithin_univ,deriv_id,one_mul] using H

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
chart-invariant Bondi component (RIIE1-CLOSE E4, source L.896): the
radial operator agrees on the two original physical domains. Positivity
of the power Jacobian is proved, so no chart-factor input is assumed. -/
theorem negativePowerChart_radial {p : ℝ} {D : Set (ℝ × ℝ)}
    {r f : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hp : 0 < p) (hD : ∀ q ∈ D, q.2 < 0) (hU : UniqueDiffOn ℝ D)
    (hq : q ∈ D) (hr : DifferentiableWithinAt ℝ r D q)
    (hf : DifferentiableWithinAt ℝ f D q) :
    let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart p z.2)) '' D
    let w := fun z : ℝ × ℝ => (z.1,negativePowerChart p⁻¹ z.2)
    radial E (r ∘ w) (f ∘ w) (q.1,negativePowerChart p q.2) = radial D r f q := by
  intro E w
  have hr' := (negativePowerChart_partials hp hD hU hq hr).2
  have hf' := (negativePowerChart_partials hp hD hU hq hf).2
  have hJ : p*(-q.2)^(p-1) ≠ 0 :=
    (mul_pos hp (Real.rpow_pos_of_pos (neg_pos.mpr (hD q hq)) _)).ne'
  unfold radial
  rw [hr',hf']
  exact mul_div_mul_left _ _ (inv_ne_zero hJ)

end CriticalCollapse.EpsChainB
