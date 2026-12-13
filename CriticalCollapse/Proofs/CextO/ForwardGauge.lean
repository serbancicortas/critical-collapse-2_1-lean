module

public import CriticalCollapse.Proofs.CextO.Forward
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

@[expose] public section

namespace CriticalCollapse.CextO

open Set

/-- Graph node C3-FWD/route-anchor (C3-D1): the third
within-interval derivative under v=2 rho has factor 8, including both endpoints. -/
theorem thirdWithin_scale_two {R : ℝ} {f : ℝ → ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 3 f (Icc 0 (2 * R))) {x : ℝ} (hx : x ∈ Icc 0 R) :
    iteratedDerivWithin 3 (fun ρ => f (2 * ρ)) (Icc 0 R) x =
      8 * iteratedDerivWithin 3 f (Icc 0 (2 * R)) (2 * x) := by
  have hU := uniqueDiffOn_Icc hR
  have hU2 := uniqueDiffOn_Icc (by linarith : (0 : ℝ) < 2 * R)
  have hmap : MapsTo (fun ρ : ℝ => 2 * ρ) (Icc 0 R) (Icc 0 (2 * R)) :=
    fun ρ hρ => ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hlin : HasDerivWithinAt (fun ρ : ℝ => 2 * ρ) 2 (Icc 0 R) x := by
    simpa using (hasDerivWithinAt_id x (Icc 0 R)).const_mul (2 : ℝ)
  have h2 : iteratedDerivWithin 2 (fun ρ : ℝ => 2 * ρ) (Icc 0 R) x = 0 := by
    change iteratedDerivWithin 2 (fun ρ : ℝ => 2 * id ρ) (Icc 0 R) x = 0
    rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_id (h := hU) (hx := hx)]
    norm_num
  have h3 : iteratedDerivWithin 3 (fun ρ : ℝ => 2 * ρ) (Icc 0 R) x = 0 := by
    change iteratedDerivWithin 3 (fun ρ : ℝ => 2 * id ρ) (Icc 0 R) x = 0
    rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_id (h := hU) (hx := hx)]
    norm_num
  have hc : ContDiffWithinAt ℝ 3 (fun ρ : ℝ => 2 * ρ) (Icc 0 R) x := by fun_prop
  have he := iteratedDerivWithin_comp_three (hf (2 * x) (hmap hx)) hc hU2 hU hx hmap
  simpa only [Function.comp_def, hlin.derivWithin (hU x hx), h2, h3,
    zero_mul, mul_zero, add_zero, show (2 : ℝ) ^ 3 = 8 by norm_num, mul_comm] using he

/-- Graph node C3-FWD/route-anchor (C3-D1): model-gauge
C3 Holder data f(v)=d(v/2) imply the area-radius Holder hypothesis of the anchor,
with constant 8 C 2^alpha. All derivatives are within their closed intervals. -/
theorem areaHolder_of_modelGauge {R α C : ℝ} {d : ℝ → ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ 3 (fun v => d (v / 2)) (Icc 0 (2 * R)))
    (hHol : ∀ x ∈ Icc 0 (2 * R), ∀ y ∈ Icc 0 (2 * R),
      |iteratedDerivWithin 3 (fun v => d (v / 2)) (Icc 0 (2 * R)) x -
        iteratedDerivWithin 3 (fun v => d (v / 2)) (Icc 0 (2 * R)) y| ≤ C * |x - y| ^ α) :
    ContDiffOn ℝ 3 d (Icc 0 R) ∧
      ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
        |iteratedDerivWithin 3 d (Icc 0 R) x - iteratedDerivWithin 3 d (Icc 0 R) y| ≤
          (8 * C * (2 : ℝ) ^ α) * |x - y| ^ α := by
  let f := fun v => d (v / 2)
  have hmap : MapsTo (fun ρ : ℝ => 2 * ρ) (Icc 0 R) (Icc 0 (2 * R)) :=
    fun ρ hρ => ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have he : EqOn d (fun ρ => f (2 * ρ)) (Icc 0 R) := by
    intro ρ _
    dsimp [f]
    congr 1
    ring
  have hc : ContDiffOn ℝ 3 (fun ρ : ℝ => 2 * ρ) (Icc 0 R) := by fun_prop
  have hd : ContDiffOn ℝ 3 d (Icc 0 R) := (hf.comp hc hmap).congr he
  have he3 (x : ℝ) (hx : x ∈ Icc 0 R) :
      iteratedDerivWithin 3 d (Icc 0 R) x =
        8 * iteratedDerivWithin 3 f (Icc 0 (2 * R)) (2 * x) :=
    (iteratedDerivWithin_congr he hx).trans (thirdWithin_scale_two hR hf hx)
  refine ⟨hd, ?_⟩
  intro x hx y hy
  rw [he3 x hx, he3 y hy, ← mul_sub, abs_mul, show |(8 : ℝ)| = 8 by norm_num]
  calc 8 * |iteratedDerivWithin 3 f (Icc 0 (2 * R)) (2 * x) -
        iteratedDerivWithin 3 f (Icc 0 (2 * R)) (2 * y)|
      ≤ 8 * (C * |2 * x - 2 * y| ^ α) :=
        mul_le_mul_of_nonneg_left (hHol (2 * x) (hmap hx) (2 * y) (hmap hy)) (by norm_num)
    _ = (8 * C * (2 : ℝ) ^ α) * |x - y| ^ α := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
        show |(2 : ℝ)| = 2 by norm_num, Real.mul_rpow (by norm_num) (abs_nonneg (x - y))]
      ring

/-- Graph node C3-FWD/route-anchor: the
conditional route also accepts the C3-D1 conclusion in its displayed model-gauge
form f(v)=d_eps(v/2), and proves the required area-radius anchor hypothesis internally. -/
theorem c3Fwd_from_modelGauge_of_inputs
    (hContinuation : ClassicalContinuationStatement)
    {n : ℕ} (_hn : 4 ≤ n) {Λ εfam ε V0 : ℝ} (hΛ : Λ < 0)
    (_hε : ε ∈ Ioo 0 εfam) {rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hD1 : ContDiffOn ℝ 3 (fun v => forwardDatum n rbg φbg V0 ε (v / 2))
        (Icc 0 (2 * forwardRadius rbg V0 ε)) ∧
      ∃ C : ℝ, ∀ x ∈ Icc 0 (2 * forwardRadius rbg V0 ε),
        ∀ y ∈ Icc 0 (2 * forwardRadius rbg V0 ε),
        |iteratedDerivWithin 3 (fun v => forwardDatum n rbg φbg V0 ε (v / 2))
            (Icc 0 (2 * forwardRadius rbg V0 ε)) x -
          iteratedDerivWithin 3 (fun v => forwardDatum n rbg φbg V0 ε (v / 2))
            (Icc 0 (2 * forwardRadius rbg V0 ε)) y| ≤ C * |x - y| ^ forwardHolderExponent n)
    (hmax : IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
      (forwardDatum n rbg φbg V0 ε) (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ) :
    IsDevelopment 3 Λ (forwardRadius rbg V0 ε) (forwardDatum n rbg φbg V0 ε)
      (domainOfDependence (forwardRadius rbg V0 ε)) Ω r φ := by
  obtain ⟨hC3, C, hHol⟩ := hD1
  obtain ⟨hd, harea⟩ := areaHolder_of_modelGauge hmax.1.1 hC3 hHol
  exact hContinuation Λ hΛ _ _ hd _ (forwardHolderExponent_gt_half n)
    (8 * C * (2 : ℝ) ^ forwardHolderExponent n) harea Ω r φ hmax.1

end CriticalCollapse.CextO
