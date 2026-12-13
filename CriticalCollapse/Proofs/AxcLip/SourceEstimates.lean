module

public import CriticalCollapse.Proofs.AxcLip.ReconstructedRadius
public import CriticalCollapse.Proofs.AxcLip.Constants

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.320-L.321):
the exponential is Lipschitz with constant exp(W) on the half-line (-inf,W]. -/
theorem exp_sub_abs_le {u v W : ℝ} (hu : u ≤ W) (hv : v ≤ W) :
    |Real.exp u - Real.exp v| ≤ Real.exp W * |u - v| := by
  have h := (convex_Iic W).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (fun t ht => by simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)] using
      Real.exp_le_exp.mpr ht) hv hu
  simpa only [Real.norm_eq_abs] using h

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
the reconstructed omega has the source exponential upper bound e_*. -/
theorem reconstructed_exp_le {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hηe : η ≤ ηe) {U : Input η}
    (hU : InBall PiBound G U) (hsmall : G * η ^ 2 ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    Real.exp (reconstructedOmega e U z) ≤ expBound E₀ := by
  apply Real.exp_le_exp.mpr
  have h := reconstructedOmega_abs_bound he hηe hU hz.1 hz.2
  change reconstructedOmega e U z ≤ 3 * E₀ + 1
  exact (le_abs_self _).trans (h.trans (by linarith))

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.320):
the exponential of reconstructed omega has the eta^2 difference bound. -/
theorem reconstructed_exp_sub_le {e : Edges} {η ηe a b E₀ PiBound G : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hηe : η ≤ ηe) {U V : Input η}
    (hU : InBall PiBound G U) (hV : InBall PiBound G V) (hsmall : G * η ^ 2 ≤ 1)
    {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    |Real.exp (reconstructedOmega e U z) - Real.exp (reconstructedOmega e V z)| ≤
      expBound E₀ * η ^ 2 * ‖U.gω - V.gω‖ := by
  have hu := reconstructedOmega_abs_bound he hηe hU hz.1 hz.2
  have hv := reconstructedOmega_abs_bound he hηe hV hz.1 hz.2
  have h := exp_sub_abs_le
    ((le_abs_self _).trans (hu.trans (by linarith : 3 * E₀ + G * η ^ 2 ≤ 3 * E₀ + 1)))
    ((le_abs_self _).trans (hv.trans (by linarith : 3 * E₀ + G * η ^ 2 ≤ 3 * E₀ + 1)))
  have hω := reconstructedOmega_sub_le (hz.1.1.trans hz.1.2) e U V hz.1.1 hz.2.1
  have hη0 : 0 ≤ η := hz.1.1.trans hz.1.2
  have hxy : z.1 * z.2 ≤ η ^ 2 := by nlinarith [mul_le_mul hz.1.2 hz.2.2 hz.2.1 hη0]
  have h1 := mul_le_mul_of_nonneg_right hxy (norm_nonneg (U.gω - V.gω))
  calc
    _ ≤ expBound E₀ * |reconstructedOmega e U z - reconstructedOmega e V z| := h
    _ ≤ expBound E₀ * (η ^ 2 * ‖U.gω - V.gω‖) :=
      mul_le_mul_of_nonneg_left (hω.trans h1) (Real.exp_nonneg _)
    _ = _ := by ring

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 L.320):
the radius component of the actual pointwise Phi has the exact source
eta^2 Lipschitz bound. All assumptions are H-E, ball membership and the
stated side-length conditions, not a preassumed nonlinear estimate. -/
theorem phi_radius_sub_le {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    {U V : Input η} (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) (hη1 : η ≤ 1)
    (hω : G * η ^ 2 ≤ 1) (z : Punctured η) :
    |(phi e Λ U z).1 - (phi e Λ V z).1| ≤
      |Λ| * expBound E₀ * (1 + a + b) * η ^ 2 *
        (‖U.gω - V.gω‖ + ‖U.gr - V.gr‖) := by
  let R := reconstructedRadius he hη hηe U hU hgeo
  have hr0 : 0 ≤ reconstructedR e U z.1 := R.nonneg z.2.1
  have hr : reconstructedR e U z.1 ≤ 2 * (a + b) := by
    have h := (R.linear_bounds z.2.1.1 z.2.1.2).2
    change reconstructedR e U z.1 ≤ (1 + (1 / 50 : ℝ)) *
      (b * z.1.1 + a * z.1.2) at h
    have hx := z.2.1.1.2.trans hη1
    have hy := z.2.1.2.2.trans hη1
    have h1 := mul_le_mul_of_nonneg_left hx he.b_pos.le
    have h2 := mul_le_mul_of_nonneg_left hy he.a_pos.le
    change reconstructedR e U z.1 ≤ _
    nlinarith [he.a_pos, he.b_pos]
  have hexp := reconstructed_exp_le he hηe hV hω z.2.1
  have hΔe := reconstructed_exp_sub_le he hηe hU hV hω z.2.1
  have hΔr := reconstructedR_sub_le hη.le e U V z.2.1.1.1 z.2.1.2.1
  have hxy : z.1.1 * z.1.2 ≤ η ^ 2 := by
    nlinarith [mul_le_mul z.2.1.1.2 z.2.1.2.2 z.2.1.2.1 hη.le]
  have hΔr' : |reconstructedR e U z.1 - reconstructedR e V z.1| ≤ η ^ 2 * ‖U.gr - V.gr‖ :=
    hΔr.trans (mul_le_mul_of_nonneg_right hxy (norm_nonneg _))
  have heq : (phi e Λ U z).1 - (phi e Λ V z).1 = |Λ| / 2 *
      ((Real.exp (reconstructedOmega e U z.1) - Real.exp (reconstructedOmega e V z.1)) *
        reconstructedR e U z.1 + Real.exp (reconstructedOmega e V z.1) *
          (reconstructedR e U z.1 - reconstructedR e V z.1)) := by unfold phi; ring
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |Λ| / 2)]
  have h1 := abs_add_le
    ((Real.exp (reconstructedOmega e U z.1) - Real.exp (reconstructedOmega e V z.1)) * reconstructedR e U z.1)
    (Real.exp (reconstructedOmega e V z.1) * (reconstructedR e U z.1 - reconstructedR e V z.1))
  rw [abs_mul, abs_mul, abs_of_nonneg hr0,
    abs_of_pos (Real.exp_pos _)] at h1
  have hE : 0 ≤ expBound E₀ := Real.exp_nonneg _
  have h2 := mul_le_mul hΔe hr hr0 (by positivity : 0 ≤ expBound E₀ * η ^ 2 * ‖U.gω - V.gω‖)
  have h3 := mul_le_mul hexp hΔr' (abs_nonneg _) (Real.exp_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) (by positivity : 0 ≤ |Λ| / 2)
  have hA : 0 ≤ a + b := add_nonneg he.a_pos.le he.b_pos.le
  have hn : 0 ≤ |Λ| * expBound E₀ * η ^ 2 := by positivity
  nlinarith [mul_nonneg hn (norm_nonneg (U.gω - V.gω)),
    mul_nonneg hn (norm_nonneg (U.gr - V.gr)),
    mul_nonneg (mul_nonneg hn hA) (norm_nonneg (U.gr - V.gr))]

end CriticalCollapse.AxcLip
