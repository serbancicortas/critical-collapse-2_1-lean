module

public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.RrChainC.ConeMonotonicity
public import CriticalCollapse.Proofs.RrChainE.InverseInterval

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.RrChainE
open Set GammaCe Rrx294 RrChainA DoubleNull Elem

/-- Graph node P:region-ii-epsilon-part-2-proposition#jacobian-derivatives
(arXiv v1 L.2766--2710): both higher inverse-coordinate bounds on the actual
closed cone, including its endpoints. The landed coordinate and comparison
exports supply the chart and its uniform lower Jacobian. The nonnegative
logarithmic derivative follows from the source radius and Ray V. The single
coefficient is fixed before either sign of c, epsilon, the cone or fields;
there is no named predecessor premise or additional regularity assumption. -/
theorem jacobianDerivatives (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c eps uIn V0 : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps < 1 → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S0 := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S0 D.OmegaSq D.radius D.phi →
      HasCenterData S0 (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      let I := Icc (epsilonVSeam n c Λ eps) 0
      let g := fun y => E.OmegaSq (uEps eps,y)/partialV E.domain E.radius (uEps eps,y)
      let F := tildeV eps (c^2) |uEps eps| g
      let V := Function.invFunOn F I
      let S := Icc (F (epsilonVSeam n c Λ eps)) 0
      let ell := fun w => Real.log (g (V w))
      ∀ w ∈ S,
        |derivWithin (derivWithin V S) S w| ≤ C*eps*derivWithin ell S w ∧
        |derivWithin (derivWithin (derivWithin V S) S) S w| ≤
          C*(eps*|derivWithin (derivWithin ell S) S w|+
            eps^2*|derivWithin ell S w|^2) := by
  obtain ⟨U,hU,A,hA,HC⟩ := RrChainC.tildeVComparability n hn Λ hΛ
  refine ⟨U,hU,256*A,by positivity,?_⟩
  intro c eps uIn V0 hc he he1 huIn hu hV0 D E S0 hSol hData hradius hlapse
    I g F V S ell
  have hcompare := HC c eps uIn V0 hc he he1 huIn hu hV0 D E hSol hData hradius hlapse
  have hseam := (rrP_actualVSeamUnit D E he).1
  have hcone : ∀ x ∈ I, (uEps eps,x) ∈ E.domain :=
    fun x hx => E.cone x ⟨hx.1,hx.2.trans hV0⟩
  have hgp : ∀ x ∈ I, 0 < g x := fun x hx =>
    div_pos (E.solution.2.2.2.2.2.1 _ (hcone x hx))
      (E.dRadius_pos x ⟨hx.1,hx.2.trans hV0⟩)
  have hleft : 0 ≤ E.radius (uEps eps,epsilonVSeam n c Λ eps) := by
    rw [hradius _ ⟨le_rfl,hseam.le⟩ hseam]
    have hchart : Eiib299.chartW n (uEps eps,epsilonVSeam n c Λ eps) =
        (uEps eps,inverseOutgoingChart n (epsilonVSeam n c Λ eps)) := by
      simp only [Eiib299.chartW,inverseOutgoingChart,abs_of_neg hseam]
    rw [hchart,← rr651_inverseSeam (by omega : 1 ≤ n) E.hvC.2]
    exact (hData.1 _ ⟨hu,E.hvC.1,E.hvC.2⟩).1
  have hrall := RrChainC.tildeVComparability_radiusNonneg E hleft
  have hsign : ∀ x ∈ I, 0 ≤ derivWithin (fun y => Real.log (g y)) I x := by
    intro x hx
    have hd := (solution_logGamma_derivative E.solution E.cone E.dRadius_pos
      ⟨hx.1,hx.2.trans hV0⟩).mono (Icc_subset_Icc le_rfl hV0)
    rw [hd.derivWithin (uniqueDiffOn_Icc hseam x hx)]
    exact div_nonneg
      (mul_nonneg (hrall x ⟨hx.1,hx.2.trans hV0⟩) (sq_nonneg _))
      (E.dRadius_pos x ⟨hx.1,hx.2.trans hV0⟩).le
  have htrace : ContDiffOn ℝ 2 (fun y : ℝ => (uEps eps,y)) I :=
    contDiffOn_const.prodMk contDiffOn_id
  have hO : ContDiffOn ℝ 2 (fun y => E.OmegaSq (uEps eps,y)) I :=
    (E.solution.2.2.1.of_le (by norm_num)).comp htrace hcone
  have hrV : ContDiffOn ℝ 2 (fun y => partialV E.domain E.radius (uEps eps,y)) I :=
    (contDiffOn_partialV (n := 2) (E.solution.2.2.2.1.of_le (by norm_num))
      E.solution.2.1).comp htrace hcone
  have hell : ContDiffOn ℝ 2 (fun y => Real.log (g y)) I :=
    (hO.div hrV (fun y hy => (E.dRadius_pos y ⟨hy.1,hy.2.trans hV0⟩).ne')).log
      (fun y hy => (hgp y hy).ne')
  have hUeps : 0 < |uEps eps| := abs_pos.mpr (uEps_neg he).ne
  have hcpos : 0 < 2*|uEps eps|^(c^2) := by positivity
  have hF : ∀ x ∈ I, HasDerivWithinAt F
      (Real.exp (-(eps*(2-eps)*(Real.log (g x)-Real.log (2*|uEps eps|^(c^2)))))) I x := by
    intro x hx
    have hh := ((RrChainC.renormalizedCoordinate (a := c^2) E hseam.le hV0
      ⟨hx.1,hx.2.trans hV0⟩).2.2.2.2).mono (Icc_subset_Icc le_rfl hV0)
    convert hh using 1
    rw [Real.rpow_def_of_pos (div_pos hcpos (hgp x hx)),
      Real.log_div hcpos.ne' (hgp x hx).ne']
    congr 1
    ring
  have ha1 : c^2 ≤ 1 := (rrP_sourceParameterBounds hn hc).2.le
  have hp : (1/64 : ℝ) ≤ (4 : ℝ)^(-(c^2+2)) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
      (show (-3 : ℝ) ≤ -(c^2+2) by linarith)
    norm_num at hh
    convert hh using 1
    congr 1
    ring
  have hlower : ∀ x ∈ I, (64*A)⁻¹ ≤ derivWithin F I x := by
    intro x hx
    calc
      (64*A)⁻¹ = A⁻¹*(1/64) := by simp [mul_inv_rev]
      _ ≤ A⁻¹*(4 : ℝ)^(-(c^2+2)) :=
        mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr (by linarith))
      _ ≤ derivWithin F I x := (hcompare x hx).1
  have hh := inverseInterval_jacobianBounds hseam he.le he1.le
    (by positivity : 0 < (64*A)⁻¹) hell hF hsign hlower
  have hF0 : F 0 = 0 := by simp [F,tildeV]
  have hcoef : 4*((64*A)⁻¹)⁻¹ = 256*A := by rw [inv_inv]; ring
  simpa only [hF0,hcoef,Function.comp_def] using hh

end CriticalCollapse.RrChainE
