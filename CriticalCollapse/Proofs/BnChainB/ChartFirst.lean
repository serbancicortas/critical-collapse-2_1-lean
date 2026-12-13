module

public import CriticalCollapse.Proofs.BnChainB.Chart

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function

/-- Graph nodes BNCD-CH and BNCD-H5, logarithmic first-order chart rule
(BNCD-CLOSE §3.3; LAST6-CLOSE §3.2 step 6). The Jacobian is part of
the actual transformed lapse, and its correction is derived. -/
theorem bncdCH_first_lapse_rule {s t : Set ℝ} {x Ω : ℝ → ℝ}
    (hs : UniqueDiffOn ℝ s) (_ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 2 x s) (hΩ : ContDiffOn ℝ 1 Ω t)
    (hm : MapsTo x s t) (hpos : ∀ y ∈ t, 0 < Ω y)
    (hxp : ∀ z ∈ s, 0 < derivWithin x s z) {z : ℝ} (hz : z ∈ s) :
    derivWithin (fun y => Real.log (Ω (x y)*derivWithin x s y)) s z =
      derivWithin x s z*derivWithin (fun y => Real.log (Ω y)) t (x z)+
        iteratedDerivWithin 2 x s z/derivWithin x s z := by
  have he : EqOn (fun y => Real.log (Ω (x y)*derivWithin x s y))
      (fun y => Real.log (Ω (x y))+Real.log (derivWithin x s y)) s := by
    intro y hy
    exact Real.log_mul (hpos _ (hm hy)).ne' (hxp y hy).ne'
  have hlogΩ := hΩ.log (fun y hy => (hpos y hy).ne')
  have hdΩ : DifferentiableWithinAt ℝ (fun y => Real.log (Ω (x y))) s z :=
    (hlogΩ.comp (hx.of_le (by norm_num)) hm).differentiableOn (by norm_num) z hz
  have hdx : ContDiffOn ℝ 1 (derivWithin x s) s := hx.derivWithin hs (by norm_num)
  have hdlog : DifferentiableWithinAt ℝ (fun y => Real.log (derivWithin x s y)) s z :=
    (hdx.log (fun y hy => (hxp y hy).ne')).differentiableOn (by norm_num) z hz
  rw [derivWithin_congr he (he hz),derivWithin_fun_add hdΩ hdlog,
    derivWithin.log (hdx.differentiableOn (by norm_num) z hz) (hxp z hz).ne' (hs z hz)]
  have hc := derivWithin_comp z
    (hlogΩ.differentiableOn (by norm_num) _ (hm hz))
    (hx.differentiableOn (by norm_num) _ hz) hm
  change derivWithin ((fun y => Real.log (Ω y)) ∘ x) s z+_ = _
  rw [hc,show iteratedDerivWithin 2 x s z = derivWithin (derivWithin x s) s z by
    rw [show 2=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]]
  ring

/-- Graph node BNCD-H5, quantitative first-order transfer
(LAST6-CLOSE §3.2 step 6). The common bound D controls the sum of all
three source derivatives. The logarithmic Jacobian contributes K squared. -/
theorem bncdH5_derivative_transfer {s t : Set ℝ} {x Ω r φ : ℝ → ℝ}
    {K D : ℝ} (hK : 1 ≤ K)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hx : ContDiffOn ℝ 2 x s)
    (hΩ : ContDiffOn ℝ 1 Ω t) (hr : ContDiffOn ℝ 1 r t)
    (hφ : ContDiffOn ℝ 1 φ t) (hm : MapsTo x s t)
    (hpos : ∀ y ∈ t, 0 < Ω y)
    (hchart : ∀ z ∈ s, K⁻¹ ≤ derivWithin x s z ∧
      derivWithin x s z ≤ K ∧ |iteratedDerivWithin 2 x s z| ≤ K)
    (hsize : ∀ y ∈ t, |derivWithin r t y|+|derivWithin φ t y|+
      |derivWithin (fun v => Real.log (Ω v)) t y| ≤ D) :
    ∀ z ∈ s,
      |derivWithin (r ∘ x) s z|+|derivWithin (φ ∘ x) s z|+
      |derivWithin (fun y => Real.log (Ω (x y)*derivWithin x s y)) s z| ≤ K*D+K^2 := by
  intro z hz
  have hK0 : 0 < K := by linarith
  have hp : ∀ y ∈ s, 0 < derivWithin x s y :=
    fun y hy => (inv_pos.mpr hK0).trans_le (hchart y hy).1
  rw [bncdCH_first_lapse_rule hs ht hx hΩ hm hpos hp hz,
    derivWithin_comp z (hr.differentiableOn (by norm_num) _ (hm hz))
      (hx.differentiableOn (by norm_num) _ hz) hm,
    derivWithin_comp z (hφ.differentiableOn (by norm_num) _ (hm hz))
      (hx.differentiableOn (by norm_num) _ hz) hm,
    abs_mul,abs_mul,abs_of_pos (hp z hz)]
  have hdiv : |iteratedDerivWithin 2 x s z/derivWithin x s z| ≤ K^2 := by
    rw [abs_div,abs_of_pos (hp z hz)]
    apply (div_le_iff₀ (hp z hz)).mpr
    calc
      |iteratedDerivWithin 2 x s z| ≤ K := (hchart z hz).2.2
      _ = K^2*K⁻¹ := by field_simp
      _ ≤ K^2*derivWithin x s z :=
        mul_le_mul_of_nonneg_left (hchart z hz).1 (sq_nonneg _)
  have h1 := abs_add_le
    (derivWithin x s z*derivWithin (fun y => Real.log (Ω y)) t (x z))
    (iteratedDerivWithin 2 x s z/derivWithin x s z)
  rw [abs_mul,abs_of_pos (hp z hz)] at h1
  have hf := hsize _ (hm hz)
  have hxK := (hchart z hz).2.1
  nlinarith [mul_le_mul_of_nonneg_left hxK
    (show 0 ≤ |derivWithin r t (x z)|+|derivWithin φ t (x z)|+
      |derivWithin (fun y => Real.log (Ω y)) t (x z)| by positivity)]

end CriticalCollapse.BnChainB
