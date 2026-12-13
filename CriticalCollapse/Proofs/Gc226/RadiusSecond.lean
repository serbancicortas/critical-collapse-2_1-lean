module

public import CriticalCollapse.Proofs.Gc226.OmegaFirst

@[expose] public section

/-!
# CTX-GC(b), radius second-order part of `top₁`

Source: L.687, L.698-701 (step 1: `r = r̄∘(Ψ×Ψ)`; steps 2-3:
re-chaining, products with `Ψ′, Ψ″`). Differentiating the first-order chain rule
`∂_b r = A_b (∂_ρ̄ r̄)∘Φ + B_b (∂_t̄ r̄)∘Φ` once more produces `Ψ″(t±ρ)` factors, which is where
`[Ψ″]_β` enters the `[∂²r]_β` summand of `top₁`.
-/

namespace CriticalCollapse.Gc226

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull Gc217
open scoped ENNReal

/-- CTX-GC(b), lifted gauge factors: for `h` with
within-interval derivative `h'` on `I`, the within-`S` partials of `q ↦ h(t+ρ)` and
`q ↦ h(t−ρ)` are `h'(t+ρ)` and `∓h'(t−ρ)`. -/
theorem pd_lines {I : Set ℝ} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {h h' : ℝ → ℝ}
    (hd : ∀ t ∈ I, HasDerivWithinAt h (h' t) I t)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I) (b : Bool) :
    EqOn (pd S b (fun q => h (q.2 + q.1))) (fun q => h' (q.2 + q.1)) S ∧
      EqOn (pd S b (fun q => h (q.2 - q.1)))
        (fun q => (if b then -1 else 1) * h' (q.2 - q.1)) S := by
  let Lp : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ
  let Lm : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hLp : ∀ x, HasFDerivWithinAt (fun q : ℝ × ℝ => q.2 + q.1) Lp S x := by
    intro x
    have h := Lp.hasFDerivAt.hasFDerivWithinAt (s := S) (x := x)
    have he : (⇑Lp) = fun q : ℝ × ℝ => q.2 + q.1 := by funext q; simp [Lp]
    rwa [he] at h
  have hLm : ∀ x, HasFDerivWithinAt (fun q : ℝ × ℝ => q.2 - q.1) Lm S x := by
    intro x
    have h := Lm.hasFDerivAt.hasFDerivWithinAt (s := S) (x := x)
    have he : (⇑Lm) = fun q : ℝ × ℝ => q.2 - q.1 := by funext q; simp [Lm]
    rwa [he] at h
  constructor
  · intro x hx
    have hv := (hd _ (hcoord x hx).2).comp_hasFDerivWithinAt x (hLp x) (fun q hq => (hcoord q hq).2)
    have hv' : HasFDerivWithinAt (fun q : ℝ × ℝ => h (q.2 + q.1)) (h' (x.2 + x.1) • Lp) S x := hv
    rw [GC3.pd_apply, hv'.fderivWithin (hS x hx)]
    cases b <;> simp [Lp]
  · intro x hx
    have hu := (hd _ (hcoord x hx).1).comp_hasFDerivWithinAt x (hLm x) (fun q hq => (hcoord q hq).1)
    have hu' : HasFDerivWithinAt (fun q : ℝ × ℝ => h (q.2 - q.1)) (h' (x.2 - x.1) • Lm) S x := hu
    rw [GC3.pd_apply, hu'.fderivWithin (hS x hx)]
    cases b <;> simp [Lm]

/-- CTX-GC(b) (C3X-Z2), pointwise product rule for a Hölder-type
modulus `w ≥ 0`: `|FG(x) − FG(y)| ≤ (a b′ + b a′) w` from `|F| ≤ a`, `|ΔF| ≤ a′w`,
`|G| ≤ b`, `|ΔG| ≤ b′w`. -/
theorem abs_mul_sub_le {Fx Fy Gx Gy a a' b b' w : ℝ} (ha : |Fx| ≤ a) (hb : |Gy| ≤ b)
    (hF : |Fx - Fy| ≤ a' * w) (hG : |Gx - Gy| ≤ b' * w) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    |Fx * Gx - Fy * Gy| ≤ (a * b' + b * a') * w := by
  have e : Fx * Gx - Fy * Gy = Fx * (Gx - Gy) + Gy * (Fx - Fy) := by ring
  rw [e]
  have k1 : |Fx * (Gx - Gy)| ≤ a * (b' * w) := by
    rw [abs_mul]; exact mul_le_mul ha hG (abs_nonneg _) ha0
  have k2 : |Gy * (Fx - Fy)| ≤ b * (a' * w) := by
    rw [abs_mul]; exact mul_le_mul hb hF (abs_nonneg _) hb0
  have := abs_add_le (Fx * (Gx - Gy)) (Gy * (Fx - Fy))
  nlinarith

/-- CTX-GC(b), derivative of the first-order chain coefficients:
the within-`S` partials of `q ↦ (h(t+ρ) + s·h(t−ρ))/2` are `(h′(t+ρ) + s·(∓1)·h′(t−ρ))/2`. -/
theorem pd_coef {I : Set ℝ} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {h h' : ℝ → ℝ}
    (hd : ∀ t ∈ I, HasDerivWithinAt h (h' t) I t)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I) (s : ℝ) (b : Bool) :
    EqOn (pd S b (fun q => (h (q.2 + q.1) + s * h (q.2 - q.1)) / 2))
      (fun q => (h' (q.2 + q.1) + s * ((if b then -1 else 1) * h' (q.2 - q.1))) / 2) S := by
  let Lp : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ
  let Lm : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hLp : ∀ x, HasFDerivWithinAt (fun q : ℝ × ℝ => q.2 + q.1) Lp S x := by
    intro x
    have h := Lp.hasFDerivAt.hasFDerivWithinAt (s := S) (x := x)
    have he : (⇑Lp) = fun q : ℝ × ℝ => q.2 + q.1 := by funext q; simp [Lp]
    rwa [he] at h
  have hLm : ∀ x, HasFDerivWithinAt (fun q : ℝ × ℝ => q.2 - q.1) Lm S x := by
    intro x
    have h := Lm.hasFDerivAt.hasFDerivWithinAt (s := S) (x := x)
    have he : (⇑Lm) = fun q : ℝ × ℝ => q.2 - q.1 := by funext q; simp [Lm]
    rwa [he] at h
  intro x hx
  have hv : HasFDerivWithinAt (fun q : ℝ × ℝ => h (q.2 + q.1)) (h' (x.2 + x.1) • Lp) S x :=
    (hd _ (hcoord x hx).2).comp_hasFDerivWithinAt x (hLp x) (fun q hq => (hcoord q hq).2)
  have hu : HasFDerivWithinAt (fun q : ℝ × ℝ => h (q.2 - q.1)) (h' (x.2 - x.1) • Lm) S x :=
    (hd _ (hcoord x hx).1).comp_hasFDerivWithinAt x (hLm x) (fun q hq => (hcoord q hq).1)
  have hA := (hv.add (hu.const_mul s)).const_mul (1/2 : ℝ)
  have hA' : HasFDerivWithinAt (fun q : ℝ × ℝ => (h (q.2 + q.1) + s * h (q.2 - q.1)) / 2)
      ((1/2 : ℝ) • (h' (x.2 + x.1) • Lp + s • (h' (x.2 - x.1) • Lm))) S x := by
    convert hA using 1
    funext q; simp only [Pi.add_apply]; ring
  rw [GC3.pd_apply, hA'.fderivWithin (hS x hx)]
  cases b <;> simp [Lp, Lm] <;> ring

end CriticalCollapse.Gc226
