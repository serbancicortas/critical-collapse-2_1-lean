module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripScalarTrace
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-A (A2), (A3), (C1) at order one: transfer the two scalar matching
traces from the physical first strip to its source power chart. All
derivatives are within the original physical domain or its chart image.
This component takes the two physical numerical trace rows as inputs. -/
theorem firstStripPower_physicalScalarTrace_uniform
    (c Λ A : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0) (hA : 0 ≤ A) :
    ∃ B > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      let a := ce^2
      let m := 1/(2*(1-a))
      3/4 ≤ a → ∀ uIn uE : ℝ, -1 ≤ uIn → uE < 0 → ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}
      let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a) z.2)) '' D
      let w := fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a)⁻¹ z.2)
      IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn uE,
        let v := vCurveEps c Λ eps u
        r (u,v) ≤ |u| ∧
        |partialU D φ (u,v)-(ce/(|u|))*(1-Real.sqrt (v/u))| ≤
          A*|u|^(1-a*(a+1)+(a+1)/2) ∧
        |partialV D φ (u,v)-ce/(|v|+Real.sqrt (u*v))| ≤ A*|u|^(1-a*(a+1))) →
      ∀ u ∈ Icc uIn uE,
        let V := negativePowerChart (1-a) (vCurveEps c Λ eps u)
        |partialU E (φ ∘ w) (u,V)-ce/(|u|)| ≤ B*|u|^(1-a*(a+1)) ∧
        |Real.sqrt ((r ∘ w) (u,V))*partialV E (φ ∘ w) (u,V)| ≤ B*|V|^(m-1) := by
  obtain ⟨B,hB,HB⟩ := firstStripPower_scalarCurveTrace_uniform c Λ A hc1 hΛ hA
  refine ⟨B,hB,?_⟩
  intro eps heps ce a m ha uIn uE huIn huE Ω r φ D E w hsol htrace u hu V
  have hce : |ce| ≤ |c| := by
    change |(1-eps)*c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have ha1 : a < 1 := by
    have hac : a ≤ c^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
    exact hac.trans_lt hc1
  have ha0 : 0 < a := by linarith
  have hcn : cEps c eps ≠ 0 := by
    intro hz
    have : (3/4:ℝ) ≤ 0 := by simpa [a,ce,hz] using ha
    norm_num at this
  have hvE := vCurveEps_neg c Λ eps uE hΛ hcn huE
  have hD (z : ℝ × ℝ) (hz : z ∈ D) : z.2 < 0 := hz.2.trans_lt hvE
  let v := vCurveEps c Λ eps u
  have hu0 := hu.2.trans_lt huE
  have hv0 := vCurveEps_neg c Λ eps u hΛ hcn hu0
  have hvle : v ≤ vCurveEps c Λ eps uE := by
    change vCurveEps c Λ eps u ≤ vCurveEps c Λ eps uE
    simp only [Eps290.vCurveEps_eq_vCurve,
      Riid288.vCurve_eq (c := cEps c eps) (Λ := Λ) ha0]
    have habs : |uE| ≤ |u| := by rw [abs_of_neg huE,abs_of_neg hu0]; linarith [hu.2]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) habs (by linarith))
      (Riid288.curveK_pos _ hΛ).le)
  have hq : (u,v) ∈ D := ⟨⟨hu.1,hu.2,le_rfl,hv0.le⟩,hvle⟩
  have hchart := negativePowerChart_partials (sub_pos.mpr ha1) hD hsol.2.1 hq
    (hsol.2.2.2.2.1.differentiableOn (by norm_num) _ hq)
  have hcoord : w (u,V) = (u,v) := Prod.ext rfl
    (negativePowerChart_inverse (sub_pos.mpr ha1).ne' hv0)
  have hpow : |V|^(2*m-1) = |v|^a := by
    have hV : |V| = |v|^(1-a) := by
      change |-(-v)^(1-a)| = _
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (by linarith) _),abs_of_neg hv0]
    rw [hV,← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp [m]
    field_simp [(sub_pos.mpr ha1).ne']
    ring
  have hJ : ((1-a)*(-v)^((1-a)-1))⁻¹ = 2*m*|V|^(2*m-1) := by
    rw [hpow,← abs_of_neg hv0]
    have H := firstStripPower_reciprocalJacobian (c := c) (eps := eps) (v := v) ha1
    dsimp only at H
    rw [firstStripPower_exponent ha1] at H
    exact H.symm
  rcases htrace u hu with ⟨hr,hpu,hpv⟩
  have ht := HB eps heps ha u (huIn.trans hu.1) hu0 (r (u,v))
    (partialU D φ (u,v)) (partialV D φ (u,v)) hr hpu hpv
  change partialU E (φ ∘ w) (u,V) = partialU D φ (u,v) ∧
    partialV E (φ ∘ w) (u,V) = ((1-a)*(-v)^((1-a)-1))⁻¹*partialV D φ (u,v) at hchart
  rw [hchart.1,hchart.2,Function.comp_apply,hcoord,hJ]
  exact ht

end CriticalCollapse.EpsChainB
