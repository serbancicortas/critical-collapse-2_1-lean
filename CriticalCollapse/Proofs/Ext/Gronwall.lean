module

public import Mathlib

@[expose] public section

/-!
# Grönwall's inequality, integral form (external node `EXT:gronwall`)

Mathlib has Grönwall's inequality only in the differential form with constant coefficients
(`le_gronwallBound_of_liminf_deriv_right_le`) and a discrete form. The graph consumers
(P52#pointwise-du-phi, P51#difference-pointwise-du, BNC-08, BP-PERT-LOC, MG-VOL, MG-W3V, MG-PSIp,
C3-HOL, GT-CT-S0R, CTX-HOL, CTX-GOU, GT-18p, GT-22) use the *integral* form
`f(t) ≤ a(t) + ∫_{t₀}^t k f`. This file proves:

* `gronwall_integral`: the general bound
  `f(t) ≤ a(t) + ∫_{t₀}^t a(s) k(s) exp(∫_s^t k) ds` for continuous `f, a, k` with `k ≥ 0`;
* `gronwall_integral_of_monotoneOn`: the corollary `f ≤ a · exp (∫ k)` for nondecreasing `a`
  (the form recorded in the node's SOURCE_CONCLUSION);
* `gronwall_integral_const`: constant coefficients, `f ≤ A e^{κ (t - t₀)}`;
* `gronwall2D_rect` / `gronwall2D_rect_Icc`: the two-dimensional characteristic (rectangle)
  Grönwall lemma of GT-22 step D (flagged as missing infrastructure
  at).
-/

namespace CriticalCollapse
namespace Ext

open Set MeasureTheory intervalIntegral Filter Topology

/-- FTC at an interior point for a primitive of a function continuous on a closed interval. -/
lemma hasDerivAt_primitive_of_continuousOn {g : ℝ → ℝ} {a b t : ℝ}
    (hg : ContinuousOn g (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun x => ∫ s in a..x, g s) (g t) t := by
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (hg.mono hsub).intervalIntegrable
  · exact (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  · exact hg.continuousAt (Icc_mem_nhds ht.1 ht.2)

/-- A primitive of a function continuous on `[a, b]` is continuous on `[a, b]`. -/
lemma continuousOn_primitive_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun x => ∫ s in a..x, g s) (Icc a b) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := g) (a := a)
    (b := b) (by rw [uIcc_of_le hab]; exact hg.integrableOn_Icc)
  rwa [uIcc_of_le hab] at this

/-- External node EXT:gronwall (form used by P52#pointwise-du-phi, P51#difference-pointwise-du,
BNC-08, BP-PERT-LOC, MG-VOL, MG-W3V, MG-PSIp, C3-HOL, GT-CT-S0R, CTX-HOL, CTX-GOU, GT-18p, GT-22):
**Grönwall's inequality, integral form with variable coefficients.** Let `f, a, k` be continuous
on `[t₀, t₁]` with `k ≥ 0`, and suppose `f(t) ≤ a(t) + ∫_{t₀}^t k(s) f(s) ds` on `[t₀, t₁]`.
Then `f(t) ≤ a(t) + ∫_{t₀}^t a(s) k(s) exp(∫_s^t k) ds` on `[t₀, t₁]`. No sign condition on
`f` or `a` is needed. -/
theorem gronwall_integral {f a k : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : ContinuousOn f (Icc t₀ t₁)) (ha : ContinuousOn a (Icc t₀ t₁))
    (hk : ContinuousOn k (Icc t₀ t₁)) (hk0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ k t)
    (h : ∀ t ∈ Icc t₀ t₁, f t ≤ a t + ∫ s in t₀..t, k s * f s) :
    ∀ t ∈ Icc t₀ t₁, f t ≤ a t + ∫ s in t₀..t, a s * k s * Real.exp (∫ r in s..t, k r) := by
  intro t ht
  have hle : t₀ ≤ t₁ := ht.1.trans ht.2
  set K : ℝ → ℝ := fun x => ∫ s in t₀..x, k s with hK
  set F : ℝ → ℝ := fun x => ∫ s in t₀..x, k s * f s with hF
  set H : ℝ → ℝ := fun x => ∫ s in t₀..x, Real.exp (-K s) * (k s * a s) with hH
  set G : ℝ → ℝ := fun x => Real.exp (-K x) * F x - H x with hG
  have hKc : ContinuousOn K (Icc t₀ t₁) := continuousOn_primitive_Icc hle hk
  have hkf : ContinuousOn (fun s => k s * f s) (Icc t₀ t₁) := hk.mul hf
  have hFc : ContinuousOn F (Icc t₀ t₁) := continuousOn_primitive_Icc hle hkf
  have hhc : ContinuousOn (fun s => Real.exp (-K s) * (k s * a s)) (Icc t₀ t₁) :=
    (hKc.neg.rexp).mul (hk.mul ha)
  have hHc : ContinuousOn H (Icc t₀ t₁) := continuousOn_primitive_Icc hle hhc
  have hGc : ContinuousOn G (Icc t₀ t₁) := ((hKc.neg.rexp).mul hFc).sub hHc
  have hGd : ∀ x ∈ Ioo t₀ t₁, HasDerivAt G
      (Real.exp (-K x) * (-(k x)) * F x + Real.exp (-K x) * (k x * f x)
        - Real.exp (-K x) * (k x * a x)) x := by
    intro x hx
    have hK' : HasDerivAt K (k x) x := hasDerivAt_primitive_of_continuousOn hk hx
    have hF' : HasDerivAt F (k x * f x) x := hasDerivAt_primitive_of_continuousOn hkf hx
    have hH' : HasDerivAt H (Real.exp (-K x) * (k x * a x)) x :=
      hasDerivAt_primitive_of_continuousOn hhc hx
    exact ((hK'.neg.exp).mul hF').sub hH'
  have hGanti : AntitoneOn G (Icc t₀ t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁) hGc
    · rw [interior_Icc]
      exact fun x hx => (hGd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hGd x hx).deriv]
      have hxI : x ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hx
      have h1 := h x hxI
      have h2 := hk0 x hxI
      have heq : Real.exp (-K x) * (-(k x)) * F x + Real.exp (-K x) * (k x * f x)
          - Real.exp (-K x) * (k x * a x) = Real.exp (-K x) * (k x * (f x - a x - F x)) := by
        ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos h2 (by simp only [hF]; linarith))
  have hG0 : G t₀ = 0 := by simp [hG, hF, hH, hK]
  have hGt : G t ≤ 0 := by
    rw [← hG0]; exact hGanti ⟨le_rfl, hle⟩ ht ht.1
  -- `F t ≤ exp (K t) * H t`
  have hFt : F t ≤ Real.exp (K t) * H t := by
    have h1 : Real.exp (-K t) * F t ≤ H t := by simp only [hG] at hGt; linarith
    have h2 : F t = Real.exp (K t) * (Real.exp (-K t) * F t) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have hsubt : uIcc t₀ t ⊆ Icc t₀ t₁ := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hEH : Real.exp (K t) * H t =
      ∫ s in t₀..t, a s * k s * Real.exp (∫ r in s..t, k r) := by
    simp only [hH]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc t₀ t₁ := hsubt hs
    have hsub1 : uIcc t₀ t ⊆ Icc t₀ t₁ := hsubt
    have hsub2 : uIcc t₀ s ⊆ Icc t₀ t₁ := by
      rw [uIcc_of_le hs'.1]; exact Icc_subset_Icc_right hs'.2
    have hint : ∫ r in s..t, k r = K t - K s := by
      simp only [hK]
      rw [intervalIntegral.integral_interval_sub_left ((hk.mono hsub1).intervalIntegrable)
        ((hk.mono hsub2).intervalIntegrable)]
    rw [hint, sub_eq_add_neg, Real.exp_add]
    ring
  have h1 := h t ht
  linarith

/-- External node EXT:gronwall (form used by P52#pointwise-du-phi, P51#difference-pointwise-du,
BNC-08, BP-PERT-LOC, MG-VOL, MG-W3V, MG-PSIp, C3-HOL, GT-CT-S0R, CTX-HOL, CTX-GOU, GT-18p, GT-22):
**Grönwall's inequality, nondecreasing inhomogeneity** (the node's SOURCE_CONCLUSION). Let
`f, a, k` be continuous on `[t₀, t₁]` with `k ≥ 0` and `a` nondecreasing, and suppose
`f(t) ≤ a(t) + ∫_{t₀}^t k f` on `[t₀, t₁]`. Then `f(t) ≤ a(t) · exp (∫_{t₀}^t k)` on `[t₀, t₁]`. -/
theorem gronwall_integral_of_monotoneOn {f a k : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : ContinuousOn f (Icc t₀ t₁)) (ha : ContinuousOn a (Icc t₀ t₁))
    (ha_mono : MonotoneOn a (Icc t₀ t₁))
    (hk : ContinuousOn k (Icc t₀ t₁)) (hk0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ k t)
    (h : ∀ t ∈ Icc t₀ t₁, f t ≤ a t + ∫ s in t₀..t, k s * f s) :
    ∀ t ∈ Icc t₀ t₁, f t ≤ a t * Real.exp (∫ s in t₀..t, k s) := by
  intro t ht
  have hle : t₀ ≤ t₁ := ht.1.trans ht.2
  have hmain := gronwall_integral hf ha hk hk0 h t ht
  set K : ℝ → ℝ := fun x => ∫ s in t₀..x, k s with hK
  have hKc : ContinuousOn K (Icc t₀ t₁) := continuousOn_primitive_Icc hle hk
  have hsubt : Icc t₀ t ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht.2
  have hint : ∀ s ∈ Icc t₀ t, ∫ r in s..t, k r = K t - K s := by
    intro s hs
    have hsub1 : uIcc t₀ t ⊆ Icc t₀ t₁ := by rw [uIcc_of_le ht.1]; exact hsubt
    have hsub2 : uIcc t₀ s ⊆ Icc t₀ t₁ := by
      rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right (hs.2.trans ht.2)
    simp only [hK]
    rw [intervalIntegral.integral_interval_sub_left ((hk.mono hsub1).intervalIntegrable)
      ((hk.mono hsub2).intervalIntegrable)]
  -- rewrite the integrand with `exp (K t - K s)`
  have hcongr : ∫ s in t₀..t, a s * k s * Real.exp (∫ r in s..t, k r) =
      ∫ s in t₀..t, a s * (k s * Real.exp (K t - K s)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    rw [hint s hs]; ring
  have hEc : ContinuousOn (fun s => k s * Real.exp (K t - K s)) (Icc t₀ t) :=
    (hk.mono hsubt).mul ((continuousOn_const.sub (hKc.mono hsubt)).rexp)
  have hmono : ∫ s in t₀..t, a s * (k s * Real.exp (K t - K s)) ≤
      ∫ s in t₀..t, a t * (k s * Real.exp (K t - K s)) := by
    apply intervalIntegral.integral_mono_on ht.1
    · exact ((ha.mono hsubt).mul hEc).intervalIntegrable_of_Icc ht.1
    · exact (continuousOn_const.mul hEc).intervalIntegrable_of_Icc ht.1
    · intro s hs
      apply mul_le_mul_of_nonneg_right (ha_mono (hsubt hs) ht hs.2)
      exact mul_nonneg (hk0 s (hsubt hs)) (Real.exp_pos _).le
  -- `∫_{t₀}^t k(s) exp (K t - K s) ds = exp (K t) - 1`
  have hFTC : ∫ s in t₀..t, k s * Real.exp (K t - K s) = Real.exp (K t) - 1 := by
    have hder : ∀ x ∈ Ioo t₀ t, HasDerivAt (fun s => -Real.exp (K t - K s))
        (k x * Real.exp (K t - K x)) x := by
      intro x hx
      have hx' : x ∈ Ioo t₀ t₁ := ⟨hx.1, hx.2.trans_le ht.2⟩
      have hK' : HasDerivAt K (k x) x := hasDerivAt_primitive_of_continuousOn hk hx'
      have := ((hK'.const_sub (K t)).exp).neg
      convert this using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((continuousOn_const.sub (hKc.mono hsubt)).rexp.neg) hder (hEc.intervalIntegrable_of_Icc ht.1)]
    have hK0 : K t₀ = 0 := by simp [hK]
    show -Real.exp (K t - K t) - -Real.exp (K t - K t₀) = _
    rw [hK0, sub_zero, sub_self, Real.exp_zero]
    ring
  rw [hcongr] at hmain
  rw [intervalIntegral.integral_const_mul, hFTC] at hmono
  have : a t + a t * (Real.exp (K t) - 1) = a t * Real.exp (K t) := by ring
  simp only [hK] at this hmono hmain ⊢
  linarith

/-- External node EXT:gronwall (form used by BNC-08, MG-W3V, GT-CT-S0R, CTX-GOU, GT-22 step C):
**Grönwall's inequality with constant coefficients.** If `f` is continuous on `[t₀, t₁]`,
`κ ≥ 0`, and `f(t) ≤ A + κ ∫_{t₀}^t f` on `[t₀, t₁]`, then `f(t) ≤ A e^{κ (t - t₀)}`. -/
theorem gronwall_integral_const {f : ℝ → ℝ} {t₀ t₁ A κ : ℝ}
    (hf : ContinuousOn f (Icc t₀ t₁)) (hκ : 0 ≤ κ)
    (h : ∀ t ∈ Icc t₀ t₁, f t ≤ A + ∫ s in t₀..t, κ * f s) :
    ∀ t ∈ Icc t₀ t₁, f t ≤ A * Real.exp (κ * (t - t₀)) := by
  intro t ht
  have := gronwall_integral_of_monotoneOn (a := fun _ => A) (k := fun _ => κ) hf
    continuousOn_const (fun _ _ _ _ _ => le_rfl) continuousOn_const (fun _ _ => hκ) h t ht
  simpa [intervalIntegral.integral_const, mul_comm] using this

/-- External node EXT:gronwall (form used by consumers that integrate towards the left endpoint,
e.g. along a characteristic in the decreasing direction): **backward Grönwall inequality.** Let
`f, a, k` be continuous on `[t₀, t₁]` with `k ≥ 0` and `a` nonincreasing, and suppose
`f(t) ≤ a(t) + ∫_t^{t₁} k f` on `[t₀, t₁]`. Then `f(t) ≤ a(t) · exp (∫_t^{t₁} k)` on
`[t₀, t₁]`. -/
theorem gronwall_integral_backward_of_antitoneOn {f a k : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : ContinuousOn f (Icc t₀ t₁)) (ha : ContinuousOn a (Icc t₀ t₁))
    (ha_anti : AntitoneOn a (Icc t₀ t₁))
    (hk : ContinuousOn k (Icc t₀ t₁)) (hk0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ k t)
    (h : ∀ t ∈ Icc t₀ t₁, f t ≤ a t + ∫ s in t..t₁, k s * f s) :
    ∀ t ∈ Icc t₀ t₁, f t ≤ a t * Real.exp (∫ s in t..t₁, k s) := by
  have hmaps : MapsTo (fun x : ℝ => -x) (Icc (-t₁) (-t₀)) (Icc t₀ t₁) :=
    fun x hx => ⟨le_neg.mp hx.2, neg_le.mp hx.1⟩
  have hneg : ∀ t ∈ Icc t₀ t₁, -t ∈ Icc (-t₁) (-t₀) :=
    fun t ht => ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  have key := gronwall_integral_of_monotoneOn (f := fun x => f (-x)) (a := fun x => a (-x))
    (k := fun x => k (-x)) (t₀ := -t₁) (t₁ := -t₀)
    (hf.comp continuousOn_neg hmaps) (ha.comp continuousOn_neg hmaps)
    (fun x hx y hy hxy => ha_anti (hmaps hy) (hmaps hx) (neg_le_neg hxy))
    (hk.comp continuousOn_neg hmaps) (fun x hx => hk0 _ (hmaps hx))
    (by
      intro x hx
      have h1 := h (-x) (hmaps hx)
      have e : ∫ s in -t₁..x, k (-s) * f (-s) = ∫ s in -x..t₁, k s * f s := by
        rw [intervalIntegral.integral_comp_neg (fun s => k s * f s), neg_neg]
      rw [e]; exact h1)
  intro t ht
  have h2 := key (-t) (hneg t ht)
  have e : ∫ s in -t₁..-t, k (-s) = ∫ s in t..t₁, k s := by
    rw [intervalIntegral.integral_comp_neg (fun s => k s), neg_neg, neg_neg]
  simp only [neg_neg] at h2
  rw [e] at h2
  exact h2

/-! ## The two-dimensional characteristic (rectangle) Grönwall lemma -/

/-- The exponential primitive bound: `|∫_a^x e^{λ|y-a|} dy| ≤ e^{λ|x-a|}/λ` for `λ > 0`,
for either orientation of `[a, x]`. -/
lemma abs_integral_exp_abs_le' (a x : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    |∫ y in a..x, Real.exp (lam * |y - a|)| ≤ Real.exp (lam * |x - a|) / lam := by
  rcases le_total a x with hax | hxa
  · have hcongr : ∫ y in a..x, Real.exp (lam * |y - a|) =
        ∫ y in a..x, Real.exp (lam * (y - a)) := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_le hax] at hy
      simp only [abs_of_nonneg (sub_nonneg.mpr hy.1)]
    have hderiv : ∀ y ∈ uIcc a x, HasDerivAt (fun y => Real.exp (lam * (y - a)) / lam)
        (Real.exp (lam * (y - a))) y := by
      intro y _
      have h1 : HasDerivAt (fun y => lam * (y - a)) lam y := by
        simpa using ((hasDerivAt_id y).sub_const a).const_mul lam
      have h2 := (h1.exp).div_const lam
      convert h2 using 1
      field_simp
    rw [hcongr, integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [abs_of_nonneg (sub_nonneg.mpr hax), sub_self, mul_zero, Real.exp_zero]
    have hpos : 0 ≤ Real.exp (lam * (x - a)) / lam - 1 / lam := by
      rw [← sub_div]
      apply div_nonneg _ hlam.le
      have : 0 ≤ lam * (x - a) := mul_nonneg hlam.le (sub_nonneg.mpr hax)
      linarith [Real.add_one_le_exp (lam * (x - a))]
    rw [abs_of_nonneg hpos]
    have : 0 ≤ 1 / lam := by positivity
    linarith
  · have hcongr : ∫ y in a..x, Real.exp (lam * |y - a|) =
        ∫ y in a..x, Real.exp (lam * (a - y)) := by
      refine integral_congr fun y hy => ?_
      rw [uIcc_of_ge hxa] at hy
      simp only [abs_of_nonpos (sub_nonpos.mpr hy.2), neg_sub]
    have hderiv : ∀ y ∈ uIcc a x, HasDerivAt (fun y => -(Real.exp (lam * (a - y)) / lam))
        (Real.exp (lam * (a - y))) y := by
      intro y _
      have h1 : HasDerivAt (fun y => lam * (a - y)) (-lam) y := by
        simpa using ((hasDerivAt_id y).const_sub a).const_mul lam
      have h2 := ((h1.exp).div_const lam).neg
      convert h2 using 1
      field_simp
    rw [hcongr, integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    rw [abs_of_nonpos (sub_nonpos.mpr hxa), neg_sub, sub_self, mul_zero, Real.exp_zero]
    have hpos : 0 ≤ -(1 / lam) - -(Real.exp (lam * (a - x)) / lam) := by
      rw [neg_sub_neg, ← sub_div]
      apply div_nonneg _ hlam.le
      have : 0 ≤ lam * (a - x) := mul_nonneg hlam.le (sub_nonneg.mpr hxa)
      linarith [Real.add_one_le_exp (lam * (a - x))]
    rw [abs_sub_comm, abs_of_nonneg hpos]
    have : 0 ≤ 1 / lam := by positivity
    linarith

/-- The weighted line-integral bound: if `0 ≤ w ≤ N c e^{λ|y-a|}` on the oriented interval from
`a` to `x`, then `|∫_a^x w| ≤ N c e^{λ|x-a|}/λ`. -/
lemma abs_integral_le_of_le_exp' {w : ℝ → ℝ} {a x N c lam : ℝ} (hlam : 0 < lam) (hN : 0 ≤ N)
    (hc : 0 ≤ c) (hw0 : ∀ y ∈ uIcc a x, 0 ≤ w y)
    (hw : ∀ y ∈ uIcc a x, w y ≤ N * c * Real.exp (lam * |y - a|)) :
    |∫ y in a..x, w y| ≤ N * c * (Real.exp (lam * |x - a|) / lam) := by
  have h1 : ‖∫ y in a..x, w y‖ ≤ |∫ y in a..x, N * c * Real.exp (lam * |y - a|)| := by
    apply norm_integral_le_abs_of_norm_le
    · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall ?_)
      intro y hy
      have hy' : y ∈ uIcc a x := uIoc_subset_uIcc hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 y hy')]
      exact hw y hy'
    · apply Continuous.intervalIntegrable; fun_prop
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (mul_nonneg hN hc)]
  exact mul_le_mul_of_nonneg_left (abs_integral_exp_abs_le' a x hlam) (mul_nonneg hN hc)

/-- External node EXT:gronwall (form used by GT-22#first-order-bounds step D,
, and GT-22#higher-order-induction): **two-dimensional
characteristic (rectangle) Grönwall lemma.** Let `R = uIcc u₀ u₁ ×ˢ uIcc v₀ v₁` (a closed
characteristic rectangle in any of the four quadrants at its data corner `(u₀, v₀)`), `A ≥ 0`,
`K ≥ 0`, and let `w ≥ 0` be continuous on `R` with
`w(u,v) ≤ A + K (|∫_{u₀}^u w(·,v)| + |∫_{v₀}^v w(u,·)|)` on `R`. Then
`w(u,v) ≤ 2A e^{4K(|u-u₀| + |v-v₀|)}` on `R`. -/
theorem gronwall2D_rect {u₀ u₁ v₀ v₁ A K : ℝ} {w : ℝ × ℝ → ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcont : ContinuousOn w (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hnonneg : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, 0 ≤ w p)
    (hbound : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      w p ≤ A + K * (|∫ x in u₀..p.1, w (x, p.2)| + |∫ y in v₀..p.2, w (p.1, y)|)) :
    ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      w p ≤ 2 * A * Real.exp (4 * K * (|p.1 - u₀| + |p.2 - v₀|)) := by
  set R := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ with hR
  rcases hK.eq_or_lt with hK0 | hKpos
  · intro p hp
    have h := hbound p hp
    rw [← hK0] at h ⊢
    simp only [zero_mul, add_zero, mul_zero, Real.exp_zero, mul_one] at h ⊢
    linarith
  set lam : ℝ := 4 * K with hlam_def
  have hlam : 0 < lam := by positivity
  let ψ : ℝ × ℝ → ℝ := fun p => Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) * w p
  have hRc : IsCompact R := isCompact_uIcc.prod isCompact_uIcc
  have hRne : R.Nonempty := ⟨(u₀, v₀), left_mem_uIcc, left_mem_uIcc⟩
  have hψc : ContinuousOn ψ R := by
    apply ContinuousOn.mul _ hcont
    exact (Continuous.continuousOn (by fun_prop))
  obtain ⟨pm, hpmR, hpm⟩ := hRc.exists_isMaxOn hRne hψc
  set N := ψ pm with hN_def
  have hψle : ∀ p ∈ R, ψ p ≤ N := fun p hp => hpm hp
  have hN0 : 0 ≤ N := mul_nonneg (Real.exp_pos _).le (hnonneg pm hpmR)
  have hwle : ∀ p ∈ R, w p ≤ N * Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) := by
    intro p hp
    have h := hψle p hp
    have he : Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) *
        Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) = 1 := by
      rw [← Real.exp_add]; simp
    calc w p = (Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) * w p) *
          Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) := by
            rw [mul_comm (Real.exp _) (w p), mul_assoc, he, mul_one]
      _ ≤ N * Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  have hψbound : ∀ p ∈ R, ψ p ≤ A + (2 * K / lam) * N := by
    intro p hp
    obtain ⟨hpu, hpv⟩ := hp
    have hsubu : uIcc u₀ p.1 ⊆ uIcc u₀ u₁ := uIcc_subset_uIcc left_mem_uIcc hpu
    have hsubv : uIcc v₀ p.2 ⊆ uIcc v₀ v₁ := uIcc_subset_uIcc left_mem_uIcc hpv
    have hI1 : |∫ x in u₀..p.1, w (x, p.2)| ≤
        N * Real.exp (lam * |p.2 - v₀|) * (Real.exp (lam * |p.1 - u₀|) / lam) := by
      apply abs_integral_le_of_le_exp' hlam hN0 (Real.exp_pos _).le
      · intro x hx; exact hnonneg _ ⟨hsubu hx, hpv⟩
      · intro x hx
        have := hwle (x, p.2) ⟨hsubu hx, hpv⟩
        simp only at this
        rw [mul_add, Real.exp_add] at this
        linarith [this]
    have hI2 : |∫ y in v₀..p.2, w (p.1, y)| ≤
        N * Real.exp (lam * |p.1 - u₀|) * (Real.exp (lam * |p.2 - v₀|) / lam) := by
      apply abs_integral_le_of_le_exp' hlam hN0 (Real.exp_pos _).le
      · intro y hy; exact hnonneg _ ⟨hpu, hsubv hy⟩
      · intro y hy
        have := hwle (p.1, y) ⟨hpu, hsubv hy⟩
        simp only at this
        rw [mul_add, Real.exp_add] at this
        linarith [this]
    have hwp := hbound p ⟨hpu, hpv⟩
    have hE : Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) =
        Real.exp (lam * |p.1 - u₀|) * Real.exp (lam * |p.2 - v₀|) := by
      rw [mul_add, Real.exp_add]
    set E := Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) with hEdef
    have hw2 : w p ≤ A + (2 * K / lam) * N * E := by
      rw [hE]
      have : w p ≤ A + K * (N * Real.exp (lam * |p.2 - v₀|) *
          (Real.exp (lam * |p.1 - u₀|) / lam)
          + N * Real.exp (lam * |p.1 - u₀|) * (Real.exp (lam * |p.2 - v₀|) / lam)) :=
        hwp.trans (by gcongr)
      refine this.trans (le_of_eq ?_)
      field_simp
      ring
    have hEpos : 0 < E := Real.exp_pos _
    have he : Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) * E = 1 := by
      rw [hEdef, ← Real.exp_add]; simp
    have hinv_le : Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    calc ψ p = Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) * w p := rfl
      _ ≤ Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) * (A + (2 * K / lam) * N * E) :=
          mul_le_mul_of_nonneg_left hw2 (Real.exp_pos _).le
      _ = Real.exp (-(lam * (|p.1 - u₀| + |p.2 - v₀|))) * A + (2 * K / lam) * N := by
          rw [mul_add, mul_comm ((2 * K / lam) * N) E, ← mul_assoc, he, one_mul]
      _ ≤ 1 * A + (2 * K / lam) * N := by
          gcongr
      _ = A + (2 * K / lam) * N := by ring
  have hhalf : 2 * K / lam = 1 / 2 := by
    rw [hlam_def]; field_simp; ring
  have hN : N ≤ 2 * A := by
    have h := hψbound pm hpmR
    rw [← hN_def, hhalf] at h
    linarith
  intro p hp
  have h1 := hwle p hp
  calc w p ≤ N * Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) := h1
    _ ≤ 2 * A * Real.exp (lam * (|p.1 - u₀| + |p.2 - v₀|)) :=
        mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le

/-- External node EXT:gronwall (form used by GT-22#first-order-bounds step D): **two-dimensional characteristic Grönwall lemma, standard
orientation.** On `R = [u₁,u₂] × [v₁,v₂]`, if `w ≥ 0` is continuous, `A, K ≥ 0` and
`w(u,v) ≤ A + K ∫_{v₁}^v w(u,v') dv' + K ∫_{u₁}^u w(u',v) du'` on `R`, then
`w(u,v) ≤ 2A e^{4K(u-u₁+v-v₁)}` on `R`. (Source: `w ≤ 2A + K∫w dv' + K∫w du'` is dominated by
`W = 4A e^{4K(u-u₁+v-v₁)}`; apply this with `A` replaced by `2A`.) -/
theorem gronwall2D_rect_Icc {u₁ u₂ v₁ v₂ A K : ℝ} {w : ℝ × ℝ → ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hcont : ContinuousOn w (Icc u₁ u₂ ×ˢ Icc v₁ v₂))
    (hnonneg : ∀ p ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂, 0 ≤ w p)
    (hbound : ∀ p ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂,
      w p ≤ A + K * (∫ y in v₁..p.2, w (p.1, y)) + K * ∫ x in u₁..p.1, w (x, p.2)) :
    ∀ p ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂,
      w p ≤ 2 * A * Real.exp (4 * K * (p.1 - u₁ + (p.2 - v₁))) := by
  intro p hp
  have hu : u₁ ≤ u₂ := hp.1.1.trans hp.1.2
  have hv : v₁ ≤ v₂ := hp.2.1.trans hp.2.2
  have hR : uIcc u₁ u₂ ×ˢ uIcc v₁ v₂ = Icc u₁ u₂ ×ˢ Icc v₁ v₂ := by
    rw [uIcc_of_le hu, uIcc_of_le hv]
  have key := gronwall2D_rect (u₀ := u₁) (u₁ := u₂) (v₀ := v₁) (v₁ := v₂) hA hK
    (hR ▸ hcont) (hR ▸ hnonneg) (by
      rw [hR]
      intro q hq
      have h1 : 0 ≤ ∫ x in u₁..q.1, w (x, q.2) :=
        intervalIntegral.integral_nonneg hq.1.1 fun x hx =>
          hnonneg _ ⟨⟨hx.1, hx.2.trans hq.1.2⟩, hq.2⟩
      have h2 : 0 ≤ ∫ y in v₁..q.2, w (q.1, y) :=
        intervalIntegral.integral_nonneg hq.2.1 fun y hy =>
          hnonneg _ ⟨hq.1, ⟨hy.1, hy.2.trans hq.2.2⟩⟩
      rw [abs_of_nonneg h1, abs_of_nonneg h2, mul_add]
      have := hbound q hq
      linarith) p (hR ▸ hp)
  rwa [abs_of_nonneg (sub_nonneg.mpr hp.1.1), abs_of_nonneg (sub_nonneg.mpr hp.2.1)] at key

end Ext
end CriticalCollapse
