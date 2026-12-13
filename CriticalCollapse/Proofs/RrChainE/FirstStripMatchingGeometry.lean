module

public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangle
public import CriticalCollapse.Proofs.Gt36.InverseWithin

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.4).
The prescribed matching curve in the background V chart provides
both orientations of the closed energy triangle. The inverse is
continuous even when the evaluation point is itself on the curve. -/
theorem rr64c1_matchingGeometry {n : ℕ} {c Λ eps u b : ℝ}
    (hΛ : Λ < 0) (hc : NCData.cEps c eps ≠ 0) (hn : 0 < n)
    (hu : u ≤ b) (hb : b < 0) :
    let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
    let s := Function.invFunOn t (Icc u b)
    let J := Icc (t u) (t b)
    Continuous t ∧ ContinuousOn s J ∧ t u ≤ t b ∧
    MapsTo s J (Icc u b) ∧ MapsTo t (Icc u b) J ∧ J ⊆ Iio 0 ∧
    (∀ x ∈ Icc u b, ∀ y ∈ J, t x ≤ y ↔ x ≤ s y) ∧
    (∀ y ∈ J, (b,y) ∈ (Icc u b ×ˢ J) ∩ {p | t p.1 ≤ p.2} ↔ y = t b) := by
  intro t s J
  let K := NCData.curveCoeffEps c Λ eps
  let q : ℝ := 1/(2*(n : ℝ))
  let beta := ((NCData.cEps c eps)^2+2)*q
  have hK : 0 < K := mul_pos
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hBeta : 0 < beta := by dsimp [beta,q]; positivity
  have hFormula : t = fun x => -(K^q*|x|^beta) := by
    funext x
    have hAlpha : NCData.alphaEps c eps / (NCData.cEps c eps)^2 =
        (NCData.cEps c eps)^2+1 := by unfold NCData.alphaEps; field_simp
    have hCurve : NCData.vCurveEps c Λ eps x =
        -(K*|x|^((NCData.cEps c eps)^2+2)) := by
      unfold NCData.vCurveEps
      rw [hAlpha]
      dsimp [K, NCData.curveCoeffEps]
      ring_nf
    change -|NCData.vCurveEps c Λ eps x|^q = _
    rw [hCurve,abs_neg,abs_of_nonneg (by positivity),Real.mul_rpow hK.le (by positivity),
      ← Real.rpow_mul (abs_nonneg x)]
  have hMono : StrictMonoOn t (Icc u b) := by
    rw [hFormula]
    exact (SmallB151.strictMonoOn_negPow (Real.rpow_pos_of_pos hK _) hBeta).mono
      (fun x hx => hx.2.trans hb.le)
  have htc : Continuous t := hFormula ▸ SmallB151.continuous_negPow hBeta.le
  have himage : t '' Icc u b = J :=
    htc.continuousOn.image_Icc_of_monotoneOn hu hMono.monotoneOn
  have hsc : ContinuousOn s J :=
    himage ▸ Gt36.gt36_continuousOn_invFunOn isCompact_Icc htc.continuousOn hMono.injOn
  have hSource (y : ℝ) (hy : y ∈ J) : y ∈ t '' Icc u b := by
    rw [himage]
    exact hy
  have hs : MapsTo s J (Icc u b) := fun y hy => Function.invFunOn_mem (hSource y hy)
  have ht : MapsTo t (Icc u b) J := fun x hx => himage ▸ mem_image_of_mem t hx
  have htneg : t b < 0 := by
    rw [hFormula]
    exact neg_lt_zero.mpr (mul_pos (Real.rpow_pos_of_pos hK q)
      (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) beta))
  refine ⟨htc,hsc,(ht (left_mem_Icc.mpr hu)).2,hs,ht,fun _ hy => hy.2.trans_lt htneg,?_,?_⟩
  · intro x hx y hy
    have hi : t (s y) = y := Function.invFunOn_eq (hSource y hy)
    calc
      t x ≤ y ↔ t x ≤ t (s y) := by rw [hi]
      _ ↔ x ≤ s y := hMono.le_iff_le hx (hs hy)
  · intro y hy
    exact ⟨fun hp => le_antisymm hy.2 hp.2,
      fun he => ⟨⟨right_mem_Icc.mpr hu,hy⟩,he.ge⟩⟩

end CriticalCollapse.RrChainE
