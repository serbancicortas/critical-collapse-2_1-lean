module

public import CriticalCollapse.Proofs.Rrx294.CoordinateDerivative

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set MeasureTheory

/-- Graph node P:region-ii-epsilon-part-2-proposition#tilde-v-comparability
(reviewed factor two): on the actual negative
source interval the integral-defined chart and its within-interval Jacobian
have the same explicit uniform bounds. This intermediate reads the background
C0 comparison as displayed, including its factor two. -/
theorem rrP_negativeCoordinateComparison {A T a m eps VEnd : ℝ}
    {gammaTrace : ℝ → ℝ}
    (hA : 1 ≤ A) (hT : 0 < T) (hT1 : T ≤ 1)
    (ha : 0 ≤ a + 2) (hm : 0 ≤ m) (he0 : 0 < eps) (he1 : eps < 1)
    (hcut : T ^ (-2 * eps) = 4) (hVEnd : VEnd < 0) (hVEnd1 : |VEnd| ≤ 1)
    (hF : ContinuousOn (fun V => (2*T^a/gammaTrace V)^(eps*(2-eps))) (Icc VEnd 0))
    (hC0 : ∀ V ∈ Icc VEnd 0,
      A⁻¹ * (T^(a+2)+|V|^m) ≤ 2*T^a/gammaTrace V ∧
      2*T^a/gammaTrace V ≤ 2*A*(T^(a+2)+|V|^m)) :
    ∀ V ∈ Icc VEnd 0,
      A⁻¹*(4 : ℝ)^(-(a+2)) ≤
        derivWithin (tildeV eps a T gammaTrace) (Icc VEnd 0) V ∧
      derivWithin (tildeV eps a T gammaTrace) (Icc VEnd 0) V ≤ 4*A ∧
      A⁻¹*(4 : ℝ)^(-(a+2))*|V| ≤ |tildeV eps a T gammaTrace V| ∧
      |tildeV eps a T gammaTrace V| ≤ 4*A*|V| := by
  have hpoint : ∀ V ∈ Icc VEnd 0,
      A⁻¹*(4 : ℝ)^(-(a+2)) ≤ (2*T^a/gammaTrace V)^(eps*(2-eps)) ∧
      (2*T^a/gammaTrace V)^(eps*(2-eps)) ≤ 4*A := by
    intro V hV
    have hV1 : |V| ≤ 1 := by
      rw [abs_of_nonpos hV.2]
      rw [abs_of_neg hVEnd] at hVEnd1
      linarith [hV.1]
    exact rrP_coordinateJacobianBounds hA hT hT1 (abs_nonneg V) hV1 ha hm
      he0 he1 hcut (hC0 V hV).1 (hC0 V hV).2
  intro V hV
  obtain ⟨hlo,hhi⟩ := hpoint V hV
  obtain ⟨hcoordlo,hcoordhi⟩ := rrP_tildeV_comparability hV.1 hV.2
    (mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (by norm_num) _)) hF hpoint
  rw [tildeV_derivWithin hVEnd hV hF]
  exact ⟨hlo,hhi,hcoordlo,hcoordhi⟩

end CriticalCollapse.Rrx294
