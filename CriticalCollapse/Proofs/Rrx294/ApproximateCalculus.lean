module

public import CriticalCollapse.Proofs.Rrx294.ApproximateFields
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2718-2720): the derivative of the explicitly normalized reciprocal lapse. -/
theorem approximateSolutionStrip_weightDerivative {Λ a uEnd u V : ℝ}
    {gEnd : ℝ → ℝ} (ha : 0 ≤ a) (hu : u < 0) :
    HasDerivWithinAt (fun s => stripInvGammaWeight Λ a uEnd gEnd (s, V))
      (-(|Λ| / 4) * |u| ^ (a + 1)) (Iio 0) u := by
  have hpow := (hasDerivAt_abs_neg hu).rpow_const
    (p := a + 2) (Or.inl (abs_pos.mpr hu.ne).ne')
  have h := (hasDerivAt_const u (|uEnd| ^ a / gEnd V)).add
    ((hpow.sub_const (|uEnd| ^ (a + 2))).const_mul (|Λ| / (4 * (a + 2))))
  convert h.hasDerivWithinAt using 1
  · rfl
  · rw [show a + 2 - 1 = a + 1 by ring]
    field_simp [show a + 2 ≠ 0 by linarith]
    ring

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2718-2720): the exact gamma equation holds with derivatives within
u<0; no global regularity premise is imposed on the data. -/
theorem approximateSolutionStrip_gammaODE {Λ a uEnd u V : ℝ}
    {gEnd : ℝ → ℝ} (ha : 0 ≤ a) (hu : u ≤ uEnd) (huEnd : uEnd < 0)
    (hg : 0 < gEnd V) :
    HasDerivWithinAt (fun s => stripGammaA Λ a uEnd gEnd (s, V))
      (|u|⁻¹ * stripGammaA Λ a uEnd gEnd (u, V) *
        ((|Λ| / 4) * |u| ^ (2 : ℕ) * stripGammaA Λ a uEnd gEnd (u, V) - a))
      (Iio 0) u := by
  have hu0 : u < 0 := hu.trans_lt huEnd
  have hU : 0 < |u| := abs_pos.mpr hu0.ne
  have hw := (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hu huEnd hg).1
  have hN := ((hasDerivAt_abs_neg hu0).rpow_const
    (p := a) (Or.inl hU.ne')).hasDerivWithinAt (s := Iio 0)
  have hD := approximateSolutionStrip_weightDerivative (Λ := Λ) (uEnd := uEnd)
    (gEnd := gEnd) (V := V) ha hu0
  have h := hN.div hD hw.ne'
  have hminus : |u| ^ (a - 1) = |u| ^ a / |u| := by
    rw [Real.rpow_sub hU, Real.rpow_one]
  have hplus : |u| ^ (a + 1) = |u| ^ a * |u| := by
    rw [Real.rpow_add hU, Real.rpow_one]
  convert h using 1
  · rfl
  · dsimp only [stripGammaA]
    rw [hminus, hplus]
    field_simp [hw.ne', hU.ne']
    ring

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2718-2720): the independent approximate outgoing radius derivative
satisfies its exact logarithmic transport equation within u<0. -/
theorem approximateSolutionStrip_dvRODE {Λ a uEnd u V : ℝ}
    {gEnd rVEnd : ℝ → ℝ} (ha : 0 ≤ a) (hu : u ≤ uEnd) (huEnd : uEnd < 0)
    (hg : 0 < gEnd V) (hr : 0 < rVEnd V) :
    HasDerivWithinAt (fun s => Real.log (stripDvRA Λ a uEnd gEnd rVEnd (s, V)))
      (-(|Λ| / 4) * |u| * stripGammaA Λ a uEnd gEnd (u, V)) (Iio 0) u := by
  have hu0 : u < 0 := hu.trans_lt huEnd
  have hU : 0 < |u| := abs_pos.mpr hu0.ne
  have hT : 0 < |uEnd| ^ a := Real.rpow_pos_of_pos (abs_pos.mpr huEnd.ne) _
  have h0 : 0 < |uEnd| ^ a / gEnd V := div_pos hT hg
  have hw := (approximateSolutionStrip_gamma_pos (Λ := Λ) ha hu huEnd hg).1
  have hD := approximateSolutionStrip_weightDerivative (Λ := Λ) (uEnd := uEnd)
    (gEnd := gEnd) (V := V) ha hu0
  have h := ((hD.div_const (|uEnd| ^ a / gEnd V)).const_mul (rVEnd V)).log
    (mul_pos hr (div_pos hw h0)).ne'
  have hplus : |u| ^ (a + 1) = |u| ^ a * |u| := by
    rw [Real.rpow_add hU, Real.rpow_one]
  convert h using 1
  · rfl
  · dsimp only [stripGammaA, stripDvRA]
    rw [hplus]
    field_simp [hr.ne', h0.ne', hw.ne', hT.ne', hg.ne']

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2727): the exact outgoing scalar derivative,
computed within an arbitrary source outgoing interval. -/
theorem approximateSolutionStrip_scalarV (uEnd VEnd u V : ℝ)
    (φ : ℝ × ℝ → ℝ) (S : Set ℝ) :
    derivWithin (fun t => stripPhiA uEnd VEnd φ (u, t)) S V =
      Real.sqrt (|uEnd| / |u|) * derivWithin (fun t => φ (uEnd, t)) S V := by
  simp only [stripPhiA, derivWithin_const_add, derivWithin_const_mul_field,
    derivWithin_sub_const]

end CriticalCollapse.Rrx294
