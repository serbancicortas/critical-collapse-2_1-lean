module

public import CriticalCollapse.Proofs.RrChainE.FirstStripRegionIRadiusTraces
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData RiiEps

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2 and 2.5).
The matching radius comparison and the positive outgoing derivative
give the perturbed radius lower bound on each closed outgoing slice. -/
theorem rr64c1_positiveRadiusOfMatching {n : ℕ} {Λ B : ℝ} (hB : 0 ≤ B) :
    ∃ E > 0, ∀ {uIn eps : ℝ} {r rE : ℝ × ℝ → ℝ},
      0 < eps → eps ≤ E → uIn < sourceConeCutoff eps → |uIn| ≤ 1 →
      let D := firstStripSourceDomain n Λ uIn eps
      let t := fun x => b0Vchart n (vCurveEps (b0c n) Λ eps x)
      DifferentiableOn ℝ rE D →
      (∀ p ∈ D, 0 < partialV D rE p) →
      (∀ p ∈ D, |p.1|/3 ≤ r p) →
      (∀ x ∈ Icc uIn (sourceConeCutoff eps),
        |rE (x,t x)-r (x,t x)| ≤ B*eps*|x|^3) →
      ∀ p ∈ D, |p.1|/6 ≤ rE p ∧ 0 < rE p ∧ (rE p)⁻¹ ≤ 6*|p.1|^(-1 : ℝ) := by
  let E := 1/(6*(B+1))
  refine ⟨E,by positivity,?_⟩
  intro uIn eps r rE he hE hIn hSmall D t hDiff hSign hBg hMatch p hp
  have hPNeg : p.1 < 0 := hp.2.1.trans_lt (uEps_neg he)
  have hw : 0 < |p.1| := abs_pos.mpr hPNeg.ne
  have hw₁ : |p.1| ≤ 1 :=
    (by rw [abs_of_neg hPNeg,abs_of_neg (hIn.trans (uEps_neg he))]
        exact neg_le_neg hp.1 : |p.1| ≤ |uIn|).trans hSmall
  have ht : t p.1 = b0Vchart n (vCurve ((1-eps)*b0c n) Λ p.1) := by
    simp only [t,vCurveEps,zEps,cEps,alphaEps,vCurve,zC,alphaC,neg_mul,Real.rpow_eq_pow]
  have hLow : t p.1 ≤ p.2 := ht.symm ▸ hp.2.2.1
  have hx : p.1 ∈ Icc uIn (sourceConeCutoff eps) := ⟨hp.1,hp.2.1⟩
  let J := Icc (t p.1) p.2
  have hLine : MapsTo (fun y : ℝ => (p.1,y)) J D := by
    intro y hy
    have hY : b0Vchart n (vCurve ((1-eps)*b0c n) Λ p.1) ≤ y := ht ▸ hy.1
    exact ⟨hp.1,hp.2.1,hY,hy.2.trans hp.2.2.2⟩
  have hLeft := left_mem_Icc.mpr hLow
  have hRight := right_mem_Icc.mpr hLow
  have hDer (y : ℝ) (hy : y ∈ J) :
      HasDerivWithinAt (fun z : ℝ => rE (p.1,z)) (partialV D rE (p.1,y)) J y := by
    have hPath : HasDerivWithinAt (fun z : ℝ => (p.1,z)) ((0 : ℝ),(1 : ℝ)) J y :=
      (hasDerivWithinAt_const y J p.1).prodMk (hasDerivWithinAt_id y J)
    exact (hDiff _ (hLine hy)).hasFDerivWithinAt.comp_hasDerivWithinAt y hPath hLine
  have hMono : MonotoneOn (fun y : ℝ => rE (p.1,y)) J :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y hy => (hDer y hy).continuousWithinAt)
      (fun y hy => (hDer y (interior_subset hy)).mono interior_subset)
      (fun y hy => (hSign _ (hLine (interior_subset hy))).le)
  have hUp := hMono hLeft hRight hLow
  have hSmallE : B*eps ≤ 1/6 := by
    have hB' : B ≤ B+1 := by linarith
    calc
      B*eps ≤ (B+1)*eps := mul_le_mul_of_nonneg_right hB' he.le
      _ ≤ (B+1)*(1/(6*(B+1))) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 1/6 := by field_simp
  have hBudget : B*eps*|p.1|^3 ≤ |p.1|/6 := by
    have hCube : |p.1|^3 ≤ |p.1| := by
      have hSq : |p.1|^2 ≤ (1:ℝ) := by simpa using pow_le_pow_left₀ hw.le hw₁ 2
      calc
        _ = |p.1|^2*|p.1| := by ring
        _ ≤ 1*|p.1| := mul_le_mul_of_nonneg_right hSq hw.le
        _ = _ := one_mul _
    calc
      _ ≤ (1/6)*|p.1|^3 := mul_le_mul_of_nonneg_right hSmallE (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hCube (by norm_num : 0 ≤ (1:ℝ)/6)]
  have hBgAt := hBg _ (hLine hLeft)
  have hAbs := (neg_abs_le (rE (p.1,t p.1)-r (p.1,t p.1))).trans' (neg_le_neg ((hMatch _ hx).trans hBudget))
  have hRadius : |p.1|/6 ≤ rE p := by
    change rE (p.1,t p.1) ≤ rE p at hUp
    change |p.1|/3 ≤ r (p.1,t p.1) at hBgAt
    linarith only [hUp,hBgAt,hAbs]
  have hw6 : 0 < |p.1|/6 := by positivity
  refine ⟨hRadius,hw6.trans_le hRadius,?_⟩
  rw [Real.rpow_neg hw.le,Real.rpow_one]
  calc
    _ ≤ (|p.1|/6)⁻¹ := (inv_le_inv₀ (hw6.trans_le hRadius) hw6).2 hRadius
    _ = _ := by rw [inv_div,div_eq_mul_inv]

end CriticalCollapse.RrChainE
