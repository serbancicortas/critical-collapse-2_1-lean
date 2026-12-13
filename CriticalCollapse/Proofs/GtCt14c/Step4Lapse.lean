module

public import CriticalCollapse.Proofs.GtCt14c.BallLower

/-!
# GT-CT-14, step 4 (lapse component): `‖∂² D[H_ω]‖ ≤ M̄` on `𝔅(M̄)`

 (step 4, second bullet):
`‖∂²D[H_ω]‖ ≤ sup|H_ω| + δ‖H_ω‖_{C¹} ≤ (‖F‖_{C¹} + δ)² + 2|Λ|e^{𝐌δ²} + C(𝐌)δ ≤ 𝐌`
for `δ ≤ δ_a(𝐌)`. Here the threshold is explicit: `4M̄δ ≤ 1`. The inputs are D1's
second-order bound (`gtCtD1_secondOrderBound`), the lower-order ball bounds (`BallLower`) and
FL-A through them.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology Abel Loc4 Loc4b S0R Flat SmallSet2.Unique

theorem exp_le_one_add_two_abs {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * |x| := by
  rcases le_or_gt x 0 with h | h
  · have := Real.exp_le_one_iff.2 h
    have := abs_nonneg x
    linarith
  · have h1 := Real.exp_bound_div_one_sub_of_interval' h (by linarith)
    have h2 : 1 / (1 - x) ≤ 1 + 2 * |x| := by
      rw [abs_of_pos h, div_le_iff₀ (by linarith)]
      nlinarith
    linarith

/-- The partials of the lapse source `H_ω = φ_t² − φ_ρ² + 2|Λ|e^ω`. -/
theorem pd_lapseSource {Λ t₀ δ : ℝ} (hδ : 0 < δ) {X : Triple}
    (hω : ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ)) (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (d : Bool) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    pd (deltaJ t₀ δ) d (lapseSource Λ t₀ δ X) p =
      2 * partialV (deltaJ t₀ δ) X.2.2 p * pd (deltaJ t₀ δ) d (partialV (deltaJ t₀ δ) X.2.2) p -
      2 * partialU (deltaJ t₀ δ) X.2.2 p * pd (deltaJ t₀ δ) d (partialU (deltaJ t₀ δ) X.2.2) p +
      2 * |Λ| * Real.exp (X.2.1 p) * pd (deltaJ t₀ δ) d X.2.1 p := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hV : DifferentiableOn ℝ (partialV D X.2.2) D :=
    (Calc.contDiffOn_partialV hu hφ).differentiableOn one_ne_zero
  have hU : DifferentiableOn ℝ (partialU D X.2.2) D :=
    (Calc.contDiffOn_partialU hu hφ).differentiableOn one_ne_zero
  have hw : DifferentiableOn ℝ X.2.1 D := hω.differentiableOn two_ne_zero
  have h := (((hV p hp).hasFDerivWithinAt.pow 2).fun_sub ((hU p hp).hasFDerivWithinAt.pow 2)).fun_add
      ((hw p hp).hasFDerivWithinAt.exp.const_mul (2 * |Λ|))
  have h' := h.fderivWithin (hu p hp)
  have e : ∀ v : ℝ × ℝ, fderivWithin ℝ (lapseSource Λ t₀ δ X) D p v =
      2 * partialV D X.2.2 p * fderivWithin ℝ (partialV D X.2.2) D p v -
      2 * partialU D X.2.2 p * fderivWithin ℝ (partialU D X.2.2) D p v +
      2 * |Λ| * Real.exp (X.2.1 p) * fderivWithin ℝ X.2.1 D p v := by
    intro v
    change fderivWithin ℝ (fun q => partialV D X.2.2 q ^ 2 - partialU D X.2.2 q ^ 2 +
      2 * |Λ| * Real.exp (X.2.1 q)) D p v = _
    rw [h']
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  cases d
  · exact e (0, 1)
  · exact e (1, 0)

/-- Step 4, lapse component: on `𝔅(M̄)`, with
`4(1 + |Λ| + ‖F‖²_{C²}) ≤ M̄` and `4M̄δ ≤ 1` (so `δ ≤ 1/16`), every second partial of `D[H_ω]` is
bounded by `M̄`. -/
theorem gtCt14Map_lapse_invariant {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    ∀ p ∈ deltaJ t₀ δ, ∀ d₁ d₂ : Bool,
      |pd (deltaJ t₀ δ) d₁ (pd (deltaJ t₀ δ) d₂ (gtCt14Map Λ t₀ δ F X).2.1) p| ≤ M := by
  set D := deltaJ t₀ δ with hD
  set K := fC2Norm t₀ δ F with hK
  have hK0 : 0 ≤ K := fC2Norm_nonneg t₀ δ F
  have hΛ := abs_nonneg Λ
  have hM4 : 4 ≤ M := by nlinarith [sq_nonneg K]
  have hδ16 : δ ≤ 1 / 16 := by
    have : 16 * δ ≤ 4 * M * δ := by nlinarith
    linarith
  have hMδ2 : M * δ ^ 2 ≤ 2 := by nlinarith
  obtain ⟨-, hHw, -⟩ := gtCt14_sources_regular hδ hMδ2 hX
  have hω : ContDiffOn ℝ 2 X.2.1 D := hX.1.2.1
  have hφ : ContDiffOn ℝ 2 X.2.2 D := hX.1.2.2
  -- pointwise bounds
  have bω : ∀ q ∈ D, |X.2.1 q| ≤ δ / 16 := by
    intro q hq
    have h := ball_lapse_abs hδ hX hq
    have : M * (δ / 2) * q.1 ≤ δ / 16 := by
      have hq1 : q.1 ≤ δ / 2 := hq.2.1
      have : M * (δ / 2) * q.1 ≤ M * (δ / 2) * (δ / 2) :=
        mul_le_mul_of_nonneg_left hq1 (mul_nonneg (by linarith) (by linarith))
      nlinarith [mul_le_mul_of_nonneg_right hδM hδ.le]
    linarith
  have bexp : ∀ q ∈ D, Real.exp (X.2.1 q) ≤ 1 + δ / 8 := by
    intro q hq
    have h := bω q hq
    have := exp_le_one_add_two_abs (x := X.2.1 q) (by linarith [le_abs_self (X.2.1 q)])
    linarith
  have bdω : ∀ q ∈ D, ∀ d, |pd D d X.2.1 q| ≤ M * (δ / 2) := fun q hq d =>
    (ball_lapse_pd hδ hX d hq).trans (mul_le_mul_of_nonneg_left hq.2.1 (by linarith))
  have bdφ : ∀ q ∈ D, ∀ d, |pd D d X.2.2 q| ≤ K + δ / 2 := fun q hq d => by
    have := ball_scalar_pd hδ hF hX d hq
    linarith [hq.2.1]
  have bd2φ : ∀ q ∈ D, ∀ d₁ d₂, |pd D d₁ (pd D d₂ X.2.2) q| ≤ K + 1 := fun q hq d₁ d₂ =>
    ball_scalar_pd2 hδ hF hX d₁ d₂ hq
  set M₀ := (K + δ / 2) ^ 2 + 2 * |Λ| * (1 + δ / 8) with hM₀
  set M₁ := 4 * (K + δ / 2) * (K + 1) + 2 * |Λ| * 2 * (M * (δ / 2)) with hM₁
  have hH0 : ∀ q ∈ D, |lapseSource Λ t₀ δ X q| ≤ M₀ := by
    intro q hq
    have ha := bdφ q hq false
    have hb := bdφ q hq true
    simp only [pd, Bool.false_eq_true, ite_false, ite_true] at ha hb
    have ha2 : partialV D X.2.2 q ^ 2 ≤ (K + δ / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : partialU D X.2.2 q ^ 2 ≤ (K + δ / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hc0 : 0 ≤ 2 * |Λ| * Real.exp (X.2.1 q) := by positivity
    have hc1 : 2 * |Λ| * Real.exp (X.2.1 q) ≤ 2 * |Λ| * (1 + δ / 8) :=
      mul_le_mul_of_nonneg_left (bexp q hq) (by positivity)
    have e : lapseSource Λ t₀ δ X q = partialV D X.2.2 q ^ 2 - partialU D X.2.2 q ^ 2 +
        2 * |Λ| * Real.exp (X.2.1 q) := rfl
    rw [e, abs_le]
    constructor <;> nlinarith [sq_nonneg (partialV D X.2.2 q), sq_nonneg (partialU D X.2.2 q)]
  have hH1 : ∀ q ∈ D, |partialU D (lapseSource Λ t₀ δ X) q| ≤ M₁ ∧
      |partialV D (lapseSource Λ t₀ δ X) q| ≤ M₁ := by
    intro q hq
    have key : ∀ d, |pd D d (lapseSource Λ t₀ δ X) q| ≤ M₁ := by
      intro d
      rw [pd_lapseSource hδ hω hφ d hq]
      have ha := bdφ q hq false
      have hb := bdφ q hq true
      have hda : |pd D d (partialV D X.2.2) q| ≤ K + 1 := bd2φ q hq d false
      have hdb : |pd D d (partialU D X.2.2) q| ≤ K + 1 := bd2φ q hq d true
      have hdw := bdω q hq d
      have he := bexp q hq
      simp only [pd, Bool.false_eq_true, ite_false, ite_true] at ha hb
      have hepos := Real.exp_pos (X.2.1 q)
      have t1 : |2 * partialV D X.2.2 q * pd D d (partialV D X.2.2) q| ≤
          2 * (K + δ / 2) * (K + 1) := by
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul ha hda (abs_nonneg _) (by linarith)
        nlinarith
      have t2 : |2 * partialU D X.2.2 q * pd D d (partialU D X.2.2) q| ≤
          2 * (K + δ / 2) * (K + 1) := by
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul hb hdb (abs_nonneg _) (by linarith)
        nlinarith
      have t3 : |2 * |Λ| * Real.exp (X.2.1 q) * pd D d X.2.1 q| ≤ 2 * |Λ| * 2 * (M * (δ / 2)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_abs, abs_of_pos hepos]
        have he2 : Real.exp (X.2.1 q) ≤ 2 := by linarith
        have h0 : 0 ≤ M * (δ / 2) := mul_nonneg (by linarith) (by linarith)
        have := mul_le_mul he2 hdw (abs_nonneg _) (by norm_num)
        nlinarith
      calc _ ≤ |2 * partialV D X.2.2 q * pd D d (partialV D X.2.2) q -
              2 * partialU D X.2.2 q * pd D d (partialU D X.2.2) q| +
            |2 * |Λ| * Real.exp (X.2.1 q) * pd D d X.2.1 q| := abs_add_le _ _
        _ ≤ (|2 * partialV D X.2.2 q * pd D d (partialV D X.2.2) q| +
              |2 * partialU D X.2.2 q * pd D d (partialU D X.2.2) q|) +
            |2 * |Λ| * Real.exp (X.2.1 q) * pd D d X.2.1 q| := by
              gcongr; exact abs_sub _ _
        _ ≤ M₁ := by rw [hM₁]; linarith
    exact ⟨key true, key false⟩
  -- the final numerical inequality
  have hfin : ∀ ρ, 0 ≤ ρ → ρ ≤ δ / 2 → M₀ + ρ * M₁ ≤ M := by
    intro ρ hρ0 hρ
    have hM0 : 0 ≤ M := by linarith
    have hM10 : 0 ≤ M₁ := by
      rw [hM₁]
      have := mul_nonneg hM0 hδ.le
      positivity
    have h1 : M₀ + ρ * M₁ ≤ M₀ + δ / 2 * M₁ := by gcongr
    have hΛM : |Λ| * (M * δ) ≤ |Λ| / 4 := by
      have : M * δ ≤ 1 / 4 := by linarith
      nlinarith
    set Q := K + δ / 4 + |Λ| / 4 + 2 * ((K + δ / 2) * (K + 1)) + |Λ| * (M * δ) with hQ
    have e : M₀ + δ / 2 * M₁ = K ^ 2 + 2 * |Λ| + δ * Q := by
      rw [hM₀, hM₁, hQ]; ring
    have hKK : (K + δ / 2) * (K + 1) ≤ (K + 1 / 2) * (K + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hQb : Q ≤ 6 * K ^ 2 + 6 + 2 * |Λ| := by
      rw [hQ]; nlinarith [sq_nonneg (K - 1)]
    have hQ0 : 0 ≤ Q := by
      rw [hQ]; positivity
    have h3 : δ * Q ≤ (6 * K ^ 2 + 6 + 2 * |Λ|) / 16 := by
      have : δ * Q ≤ 1 / 16 * Q := mul_le_mul_of_nonneg_right hδ16 hQ0
      linarith
    linarith
  intro p hp d₁ d₂
  have h2 := gtCtD1_secondOrderBound t₀ hδ 0 (H := lapseSource Λ t₀ δ X)
    (by exact_mod_cast hHw) hH0 hH1 hp
  have hb := hfin p.1 hp.1 hp.2.1
  change |pd D d₁ (pd D d₂ (sideD (lapseSource Λ t₀ δ X))) p| ≤ M
  cases d₁ <;> cases d₂ <;> simp only [pd, Bool.false_eq_true, ite_true, ite_false]
  · exact h2.2.2.2.trans hb
  · exact h2.2.1.trans hb
  · exact h2.2.2.1.trans hb
  · exact h2.1.trans hb

end CriticalCollapse.GtCt14
