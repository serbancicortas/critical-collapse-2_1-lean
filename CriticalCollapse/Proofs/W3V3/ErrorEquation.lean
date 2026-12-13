module

public import CriticalCollapse.Proofs.W3V3.LimitEquation

@[expose] public section

namespace CriticalCollapse.W3V3

open Set MeasureTheory intervalIntegral Filter Topology

/-- Residual forcing after subtracting the exact W equation from the quotient
of (V),. -/
noncomputable def quotientResidual {U lo hi : ℝ} (B : VolterraBox U lo hi)
    (W : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) : ℝ :=
  (B.a (p.1,p.2+h)-B.a p)*W p +
    (differenceQuotient B.a h p-partialV (Icc 0 U ×ˢ Icc lo hi) B.a p)*B.Z p +
    (differenceQuotient B.S h p-partialV (Icc 0 U ×ˢ Icc lo hi) B.S p)

/-- The sum of absolute residual terms in the second supremum defining εₕ,
. -/
noncomputable def residualMajorant {U lo hi : ℝ} (B : VolterraBox U lo hi)
    (W : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) : ℝ :=
  |B.a (p.1,p.2+h)-B.a p| * |W p| +
    |differenceQuotient B.a h p-partialV (Icc 0 U ×ˢ Icc lo hi) B.a p| * |B.Z p| +
    |differenceQuotient B.S h p-partialV (Icc 0 U ×ˢ Icc lo hi) B.S p|

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the residual forcing is bounded by the source's sum of absolute terms. -/
theorem abs_quotientResidual_le {U lo hi : ℝ} (B : VolterraBox U lo hi)
    (W : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) :
    |quotientResidual B W h p| ≤ residualMajorant B W h p := by
  unfold quotientResidual residualMajorant
  calc
    _ ≤ |(B.a (p.1,p.2+h)-B.a p)*W p +
        (differenceQuotient B.a h p-partialV (Icc 0 U ×ˢ Icc lo hi) B.a p)*B.Z p| +
        |differenceQuotient B.S h p-partialV (Icc 0 U ×ˢ Icc lo hi) B.S p| := abs_add_le _ _
    _ ≤ _ := by
      grw [abs_add_le]
      simp only [abs_mul, le_refl]

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the majorant of the residual is nonnegative. -/
theorem residualMajorant_nonneg {U lo hi : ℝ} (B : VolterraBox U lo hi)
    (W : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) : 0 ≤ residualMajorant B W h p := by
  unfold residualMajorant
  positivity

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the difference quotient error satisfies the exact subtracted Volterra equation. -/
theorem differenceQuotient_error_equation {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : satisfiesDifferenceQuotientLimitEquation B W)
    {h v : ℝ} (hh : h ≠ 0) (hv : v ∈ Icc lo hi) (hvh : v+h ∈ Icc lo hi) :
    ∀ u ∈ Icc 0 U, differenceQuotientError B.Z W h (u,v) =
      (scalarDifferenceQuotient B.z0 h v-derivWithin B.z0 (Icc lo hi) v) +
        ∫ s in 0..u, (B.a (s,v+h)*differenceQuotientError B.Z W h (s,v) +
          quotientResidual B W h (s,v)) := by
  have hac := continuousOn_box_slice B.a_reg.continuousOn hv
  have haC := continuousOn_box_slice B.a_reg.continuousOn hvh
  have hzc := continuousOn_box_slice B.Z_cont hv
  have hzC := continuousOn_box_slice B.Z_cont hvh
  have hsc := continuousOn_box_slice B.S_reg.continuousOn hv
  have hsC := continuousOn_box_slice B.S_reg.continuousOn hvh
  have hWc := continuousOn_box_slice hW.1 hv
  have hdZ : ContinuousOn (fun s => differenceQuotient B.Z h (s,v)) (Icc 0 U) :=
    (hzC.sub hzc).div_const h
  have hdA : ContinuousOn (fun s => differenceQuotient B.a h (s,v)) (Icc 0 U) :=
    (haC.sub hac).div_const h
  have hdS : ContinuousOn (fun s => differenceQuotient B.S h (s,v)) (Icc 0 U) :=
    (hsC.sub hsc).div_const h
  have hlim : ∀ u ∈ Icc 0 U, W (u,v) = derivWithin B.z0 (Icc lo hi) v +
      ∫ s in 0..u, (B.a (s,v)*W (s,v)+limitForcing B (s,v)) := by
    intro u hu
    simpa only [limitForcing, add_assoc] using hW.2 u hu v hv
  have he := volterraDifference_equation hdZ hWc haC hac
    ((hdA.mul hzc).add hdS)
    (continuousOn_box_slice (continuousOn_limitForcing B) hv)
    (fun u hu => by
      simpa only [Pi.add_apply, Pi.mul_apply, add_assoc] using
        differenceQuotient_volterra_identity B hu hv hvh hh) hlim
  intro u hu
  convert he u hu using 1
  · rfl
  · congr 1
    apply integral_congr
    intro s _
    dsimp [differenceQuotientError, quotientResidual, limitForcing]
    ring

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the residual is continuous along every characteristic on which the step is admissible. -/
theorem continuousOn_quotientResidual_slice {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (Icc 0 U ×ˢ Icc lo hi))
    {h v : ℝ} (hv : v ∈ Icc lo hi) (hvh : v+h ∈ Icc lo hi) :
    ContinuousOn (fun s => quotientResidual B W h (s,v)) (Icc 0 U) := by
  have hac := continuousOn_box_slice B.a_reg.continuousOn hv
  have haC := continuousOn_box_slice B.a_reg.continuousOn hvh
  have hsc := continuousOn_box_slice B.S_reg.continuousOn hv
  have hsC := continuousOn_box_slice B.S_reg.continuousOn hvh
  have hK := (uniqueDiffOn_Icc B.u₁_positive).prod (uniqueDiffOn_Icc B.v_bounds)
  have hav := continuousOn_box_slice (DoubleNull.contDiffOn_partialV (n := 0)
    (B.a_reg.of_le (by norm_num)) hK).continuousOn hv
  have hsv := continuousOn_box_slice (DoubleNull.contDiffOn_partialV (n := 0)
    B.S_reg hK).continuousOn hv
  exact (((haC.sub hac).mul (continuousOn_box_slice hW hv)).add
    ((((haC.sub hac).div_const h).sub hav).mul (continuousOn_box_slice B.Z_cont hv))).add
      (((hsC.sub hsc).div_const h).sub hsv)

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
from bounds on the actual datum error and residual majorant, derive both the
integral error inequality and its Gronwall bound. -/
theorem differenceQuotient_error_estimate {U lo hi : ℝ} (B : VolterraBox U lo hi)
    {W : ℝ × ℝ → ℝ} (hW : satisfiesDifferenceQuotientLimitEquation B W)
    {h v M e₀ e₁ : ℝ} (hh : h ≠ 0) (hv : v ∈ Icc lo hi) (hvh : v+h ∈ Icc lo hi)
    (hM : 0 ≤ M) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁)
    (ha : ∀ s ∈ Icc 0 U, |B.a (s,v+h)| ≤ M)
    (hd : |scalarDifferenceQuotient B.z0 h v-derivWithin B.z0 (Icc lo hi) v| ≤ e₀)
    (hr : ∀ s ∈ Icc 0 U, residualMajorant B W h (s,v) ≤ e₁) :
    (∀ u ∈ Icc 0 U, |differenceQuotientError B.Z W h (u,v)| ≤
      e₀+U*e₁+M*∫ s in 0..u, |differenceQuotientError B.Z W h (s,v)|) ∧
    ∀ u ∈ Icc 0 U, |differenceQuotientError B.Z W h (u,v)| ≤
      (e₀+U*e₁)*Real.exp (M*U) := by
  have hEc : ContinuousOn (fun s => differenceQuotientError B.Z W h (s,v))
      (Icc 0 U) :=
    (((continuousOn_box_slice B.Z_cont hvh).sub
      (continuousOn_box_slice B.Z_cont hv)).div_const h).sub
        (continuousOn_box_slice hW.1 hv)
  exact residualEquation_bound hEc
    (continuousOn_box_slice B.a_reg.continuousOn hvh)
    (continuousOn_quotientResidual_slice B hW.1 hv hvh) hM he₀ he₁ hd ha
    (fun s hs => (abs_quotientResidual_le B W h (s,v)).trans (hr s hs))
    (differenceQuotient_error_equation B hW hh hv hvh)

/-- Graph node MG-W3V#dv3phi/route-difference-quotients:
the previously checked pointwise error majorant is exactly the datum error plus
the time length times the residual majorant. -/
theorem volterraErrorMajorant_eq {U lo hi : ℝ} (B : VolterraBox U lo hi)
    (W : ℝ × ℝ → ℝ) (h : ℝ) (p : ℝ × ℝ) :
    volterraErrorMajorant B W h p =
      |scalarDifferenceQuotient B.z0 h p.2-derivWithin B.z0 (Icc lo hi) p.2| +
        U*residualMajorant B W h p := rfl

end CriticalCollapse.W3V3
