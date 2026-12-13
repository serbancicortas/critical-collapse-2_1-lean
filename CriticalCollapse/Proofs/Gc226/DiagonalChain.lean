module

public import CriticalCollapse.Proofs.GC3.C3xGC3

@[expose] public section

/-!
# CTX-GC(b), first-order chain rule for diagonal gauge pullbacks

Source: L.698 (proof step 1: `φ = φ̄∘(Ψ×Ψ)`,
`ω = ω̄∘(Ψ×Ψ) + log Ψ′(u) + log Ψ′(v)`, `r = r̄∘(Ψ×Ψ)`). In `(ρ,t)` coordinates the diagonal map
is given by `Loc4b.diagonalGaugeRhoT G (ρ,t) = ((G(v)−G(u))/2, (G(v)+G(u))/2)`,
`u = t−ρ`, `v = t+ρ`. Its within-domain partials give
`∂_b(f∘Φ) = ½(G′(v) + σ_b G′(u)) (∂_ρ̄ f)∘Φ + ½(G′(v) − σ_b G′(u)) (∂_t̄ f)∘Φ`,
`σ_ρ = 1`, `σ_t = −1`, with every derivative taken within its domain.
-/

namespace CriticalCollapse.Gc226

open Set Loc4b

/-- CTX-GC(b), first-order chain rule: for a gauge `G`
differentiable on the interval `I`, a `(ρ,t)` domain `S` with unique within-derivatives whose
null coordinates `t∓ρ` lie in `I`, and `f` differentiable on a set `T ⊇ Φ(S)`, the within-`S`
partial `pd S b` of `f ∘ Φ`, `Φ = diagonalGaugeRhoT G`, equals
`½(G′(t+ρ) + σ G′(t−ρ))·(∂_ρ̄f)(Φ) + ½(G′(t+ρ) − σ G′(t−ρ))·(∂_t̄f)(Φ)`, `σ = ±1` for `b = ρ, t`. -/
theorem diagonal_pd_comp {G : ℝ → ℝ} {I : Set ℝ} {S T : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hG : DifferentiableOn ℝ G I)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I)
    (hmap : MapsTo (diagonalGaugeRhoT G) S T) {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f T)
    (b : Bool) :
    EqOn (pd S b (f ∘ diagonalGaugeRhoT G))
      (fun q => (derivWithin G I (q.2 + q.1) + (if b then 1 else -1) * derivWithin G I (q.2 - q.1)) / 2 *
          pd T true f (diagonalGaugeRhoT G q) +
        (derivWithin G I (q.2 + q.1) - (if b then 1 else -1) * derivWithin G I (q.2 - q.1)) / 2 *
          pd T false f (diagonalGaugeRhoT G q)) S := by
  let ψ₁ : ℝ × ℝ → ℝ := fun q => (diagonalGaugeRhoT G q).1
  let ψ₂ : ℝ × ℝ → ℝ := fun q => (diagonalGaugeRhoT G q).2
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
  have hv : ∀ x ∈ S, HasFDerivWithinAt (fun q : ℝ × ℝ => G (q.2 + q.1))
      (derivWithin G I (x.2 + x.1) • Lp) S x := fun x hx =>
    (hG _ (hcoord x hx).2).hasDerivWithinAt.comp_hasFDerivWithinAt x (hLp x)
      (fun q hq => (hcoord q hq).2)
  have hu : ∀ x ∈ S, HasFDerivWithinAt (fun q : ℝ × ℝ => G (q.2 - q.1))
      (derivWithin G I (x.2 - x.1) • Lm) S x := fun x hx =>
    (hG _ (hcoord x hx).1).hasDerivWithinAt.comp_hasFDerivWithinAt x (hLm x)
      (fun q hq => (hcoord q hq).1)
  have h1 : ∀ x ∈ S, HasFDerivWithinAt ψ₁
      ((1/2 : ℝ) • (derivWithin G I (x.2 + x.1) • Lp - derivWithin G I (x.2 - x.1) • Lm)) S x := by
    intro x hx
    have h := ((hv x hx).sub (hu x hx)).const_mul (1/2 : ℝ)
    convert h using 1
    funext q; simp only [ψ₁, diagonalGaugeRhoT, Pi.sub_apply]; ring
  have h2 : ∀ x ∈ S, HasFDerivWithinAt ψ₂
      ((1/2 : ℝ) • (derivWithin G I (x.2 + x.1) • Lp + derivWithin G I (x.2 - x.1) • Lm)) S x := by
    intro x hx
    have h := ((hv x hx).add (hu x hx)).const_mul (1/2 : ℝ)
    convert h using 1
    funext q; simp only [ψ₂, diagonalGaugeRhoT, Pi.add_apply]; ring
  have hd1 : DifferentiableOn ℝ ψ₁ S := fun x hx => (h1 x hx).differentiableWithinAt
  have hd2 : DifferentiableOn ℝ ψ₂ S := fun x hx => (h2 x hx).differentiableWithinAt
  have hmap' : MapsTo (fun q => (ψ₁ q, ψ₂ q)) S T := hmap
  have hc := GC3.pd_comp hS hf hd1 hd2 hmap' b
  intro x hx
  have hcx := hc hx
  change pd S b (f ∘ fun q => (ψ₁ q, ψ₂ q)) x = _
  rw [hcx]
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, GC3.pd_apply]
  rw [(h1 x hx).fderivWithin (hS x hx), (h2 x hx).fderivWithin (hS x hx)]
  cases b <;> simp [Lp, Lm] <;> ring

end CriticalCollapse.Gc226
