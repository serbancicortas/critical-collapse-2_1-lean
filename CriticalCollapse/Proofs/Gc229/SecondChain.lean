module

public import CriticalCollapse.Proofs.Gc226.RadiusCore
public import CriticalCollapse.Proofs.Gc226.ScalarFirst

@[expose] public section

/-!
# CTX-GC(b), second bullet: the second-order diagonal chain rule

Source: L.698-701 (proof steps 1-3): the chain rule for
`f = f̄∘(Ψ×Ψ)` in `(ρ,t)` coordinates, products with `Ψ′, Ψ″` (C3X-Z2) and Lipschitz factors
(C3X-Z1). With `Φ = diagonalGaugeRhoT Ψ`, `coef s = (Ψ′(t+ρ) + sΨ′(t−ρ))/2` and
`dcoef s b = ∂_b coef s = (Ψ″(t+ρ) + s(∓1)Ψ″(t−ρ))/2`,
`∂_a∂_b(f̄∘Φ) = Σ coef·coef·(∂²f̄)∘Φ + (∂f̄)∘Φ·dcoef` (generalising the inline formula of
`Gc226.radiusSecond_core` to an arbitrary `C²` field), and the combined seminorm `⟨·⟩` of the
right side is bounded by the product rule `⟨FG⟩ ≤ |F|⟨G⟩ + ⟨F⟩|G|` (`ZClass.zSemi_mul_le`).
All derivatives are within their closed domains.
-/

namespace CriticalCollapse.Gc229

open Set ZClass CentreExt Loc4 Loc4b Gc226
open scoped ENNReal

/-- C3X-Z2, product rule with real bounds: if `|F| ≤ a₀`, `⟨F⟩ ≤ a₁`,
`|G| ≤ b₀`, `⟨G⟩ ≤ b₁` on `S`, then `|FG| ≤ a₀b₀` and `⟨FG⟩ ≤ a₀b₁ + a₁b₀`. -/
theorem zmul_bound {α : ℝ} {S : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ} {a0 a1 b0 b1 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hF0 : ∀ x ∈ S, |F x| ≤ a0) (hF1 : zSemi α S F ≤ ENNReal.ofReal a1)
    (hG0 : ∀ x ∈ S, |G x| ≤ b0) (hG1 : zSemi α S G ≤ ENNReal.ofReal b1) :
    (∀ x ∈ S, |F x * G x| ≤ a0 * b0) ∧
      zSemi α S (fun q => F q * G q) ≤ ENNReal.ofReal (a0 * b1 + a1 * b0) := by
  refine ⟨fun x hx => by rw [abs_mul]; exact mul_le_mul (hF0 x hx) (hG0 x hx) (abs_nonneg _) ha0,
    ?_⟩
  have hFs := supNorm_le_ofReal hF0
  have hGs := supNorm_le_ofReal hG0
  have hFn : zNorm α S F < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hFs.trans_lt ENNReal.ofReal_lt_top, hF1.trans_lt ENNReal.ofReal_lt_top⟩
  have hGn : zNorm α S G < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hGs.trans_lt ENNReal.ofReal_lt_top, hG1.trans_lt ENNReal.ofReal_lt_top⟩
  have hm := (zSemi_mul_le α S F G hFn hGn).1
  refine hm.trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha0,
    ENNReal.ofReal_mul ha1]
  exact add_le_add (mul_le_mul hFs hG1 (by positivity) (by positivity))
    (mul_le_mul hF1 hGs (by positivity) (by positivity))

/--: `⟨F + G⟩ ≤ ⟨F⟩ + ⟨G⟩`, with real bounds. -/
theorem zadd_bound {α : ℝ} {S : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : zSemi α S F ≤ ENNReal.ofReal a) (hG : zSemi α S G ≤ ENNReal.ofReal b) :
    zSemi α S (fun q => F q + G q) ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (ReadyD179.zSemi_add_le α S F G).trans (add_le_add hF hG)

/-- Graph node CTX-GC(b), second-order chain rule for a diagonal gauge
pullback: for `Ψ` differentiable on `I` with `Ψ′` differentiable (derivative `Ψ″`) on `I`, a
`(ρ,t)` domain `S` with unique within-derivatives whose null coordinates lie in `I`, `Φ(S) ⊆ T`,
and `f`, `∂f` differentiable on `T`: on `S`,
`∂_a∂_b(f∘Φ) = coef(σ_b)(coef(σ_a)(∂_ρ∂_ρf)∘Φ + coef(−σ_a)(∂_t∂_ρf)∘Φ) + (∂_ρf)∘Φ·dcoef(σ_b,a)
 + coef(−σ_b)(coef(σ_a)(∂_ρ∂_tf)∘Φ + coef(−σ_a)(∂_t∂_tf)∘Φ) + (∂_tf)∘Φ·dcoef(−σ_b,a)`. -/
theorem diagonal_pd2_comp {Ψ : ℝ → ℝ} {I : Set ℝ} {S T : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hΨ1 : DifferentiableOn ℝ Ψ I)
    (hΨ1d : ∀ t ∈ I, HasDerivWithinAt (derivWithin Ψ I) (derivWithin (derivWithin Ψ I) I t) I t)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I)
    (hmap : MapsTo (diagonalGaugeRhoT Ψ) S T) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f T) (hf1 : ∀ j, DifferentiableOn ℝ (pd T j f) T) (aa bb : Bool) :
    let coef : ℝ → ℝ × ℝ → ℝ := fun s q =>
      (derivWithin Ψ I (q.2 + q.1) + s * derivWithin Ψ I (q.2 - q.1)) / 2
    let dcoef : ℝ → Bool → ℝ × ℝ → ℝ := fun s b q =>
      (derivWithin (derivWithin Ψ I) I (q.2 + q.1) +
        s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (q.2 - q.1))) / 2
    let σ : Bool → ℝ := fun b => if b then 1 else -1
    let g : Bool → ℝ × ℝ → ℝ := fun j => pd T j f ∘ diagonalGaugeRhoT Ψ
    let h2 : Bool → Bool → ℝ × ℝ → ℝ := fun i j => pd T i (pd T j f) ∘ diagonalGaugeRhoT Ψ
    EqOn (pd S aa (pd S bb (f ∘ diagonalGaugeRhoT Ψ)))
      (fun q => (coef (σ bb) q * (coef (σ aa) q * h2 true true q + coef (-σ aa) q * h2 false true q) +
          g true q * dcoef (σ bb) aa q) +
        (coef (-σ bb) q * (coef (σ aa) q * h2 true false q + coef (-σ aa) q * h2 false false q) +
          g false q * dcoef (-σ bb) aa q)) S := by
  intro coef dcoef σ g h2
  have hlP : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.2 + q.1) S :=
    (((contDiff_snd.add contDiff_fst : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 + q.1))).differentiable
      (by norm_num)).differentiableOn
  have hlM : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.2 - q.1) S :=
    (((contDiff_snd.sub contDiff_fst : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 - q.1))).differentiable
      (by norm_num)).differentiableOn
  have hdΦ : DifferentiableOn ℝ (diagonalGaugeRhoT Ψ) S := by
    have hP : DifferentiableOn ℝ (fun q : ℝ × ℝ => Ψ (q.2 + q.1)) S :=
      hΨ1.comp hlP (fun q hq => (hcoord q hq).2)
    have hM : DifferentiableOn ℝ (fun q : ℝ × ℝ => Ψ (q.2 - q.1)) S :=
      hΨ1.comp hlM (fun q hq => (hcoord q hq).1)
    have h1 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) - Ψ (q.2 - q.1)) / 2) S := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using (hP.sub hM).mul_const (2:ℝ)⁻¹
    have h2 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) + Ψ (q.2 - q.1)) / 2) S := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using (hP.add hM).mul_const (2:ℝ)⁻¹
    exact h1.prodMk h2
  have hΨ'd : DifferentiableOn ℝ (derivWithin Ψ I) I := fun t ht =>
    (hΨ1d t ht).differentiableWithinAt
  have hcoefd : ∀ s : ℝ, DifferentiableOn ℝ (coef s) S := by
    intro s
    have hP : DifferentiableOn ℝ (fun q : ℝ × ℝ => derivWithin Ψ I (q.2 + q.1)) S :=
      hΨ'd.comp hlP (fun q hq => (hcoord q hq).2)
    have hM : DifferentiableOn ℝ (fun q : ℝ × ℝ => derivWithin Ψ I (q.2 - q.1)) S :=
      hΨ'd.comp hlM (fun q hq => (hcoord q hq).1)
    have h1 : DifferentiableOn ℝ (fun q : ℝ × ℝ =>
        (derivWithin Ψ I (q.2 + q.1) + s * derivWithin Ψ I (q.2 - q.1)) / 2) S := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using (hP.add (hM.const_mul s)).mul_const (2:ℝ)⁻¹
    exact h1
  have hpdcoef : ∀ s : ℝ, ∀ b : Bool, EqOn (pd S b (coef s)) (dcoef s b) S :=
    fun s b => pd_coef hS hΨ1d hcoord s b
  have hgd' : ∀ j, DifferentiableOn ℝ (g j) S := fun j => (hf1 j).comp hdΦ hmap
  have hfirst : ∀ b, EqOn (pd S b (f ∘ diagonalGaugeRhoT Ψ))
      (fun q => coef (σ b) q * g true q + coef (-σ b) q * g false q) S := by
    intro b q hq
    rw [diagonal_pd_comp hS hΨ1 hcoord hmap hf b hq]
    simp only [coef, σ, g, Function.comp_apply]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hsecond_g : ∀ a j, EqOn (pd S a (g j))
      (fun q => coef (σ a) q * h2 true j q + coef (-σ a) q * h2 false j q) S := by
    intro a j q hq
    rw [diagonal_pd_comp hS hΨ1 hcoord hmap (hf1 j) a hq]
    simp only [coef, σ, h2, Function.comp_apply]
    cases a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  intro q hq
  have hd1' : DifferentiableOn ℝ (fun q => coef (σ bb) q * g true q) S :=
    (hcoefd _).mul (hgd' true)
  have hd2' : DifferentiableOn ℝ (fun q => coef (-σ bb) q * g false q) S :=
    (hcoefd _).mul (hgd' false)
  rw [GC3.pd_congr (hfirst bb) aa hq]
  have e1 := GC3.pd_add hS hd1' hd2' aa hq
  simp only [Pi.add_apply] at e1
  change pd S aa ((fun q => coef (σ bb) q * g true q) + (fun q => coef (-σ bb) q * g false q)) q = _
  rw [e1]
  have m1 := GC3.pd_mul hS (hcoefd (σ bb)) (hgd' true) aa hq
  have m2 := GC3.pd_mul hS (hcoefd (-σ bb)) (hgd' false) aa hq
  simp only [Pi.add_apply, Pi.mul_apply] at m1 m2
  change pd S aa (coef (σ bb) * g true) q + pd S aa (coef (-σ bb) * g false) q = _
  rw [m1, m2, hsecond_g aa true hq, hsecond_g aa false hq, hpdcoef _ _ hq, hpdcoef _ _ hq]

/-- Graph node CTX-GC(b), product assembly for one half of the
second-order chain rule: with `|c| ≤ A₀, ⟨c⟩ ≤ A₁` for the three coefficients, `|e| ≤ B₀,
⟨e⟩ ≤ B₁` for the `Ψ″` coefficient, `|h| ≤ M₂, ⟨h⟩ ≤ N₂` for the two composed second partials
and `|g| ≤ M₁, ⟨g⟩ ≤ N₁` for the composed first partial,
`c(c₁h₁ + c₂h₂) + g e` has sup `≤ 2A₀²M₂ + M₁B₀` and `⟨·⟩ ≤ 2A₀(A₀N₂ + A₁M₂) + 2A₀A₁M₂ + M₁B₁ + N₁B₀`. -/
theorem half_bound {α : ℝ} {S : Set (ℝ × ℝ)} {c c1 c2 h1 h2 g e : ℝ × ℝ → ℝ}
    {A0 A1 B0 B1 M1 N1 M2 N2 : ℝ} (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hM1 : 0 ≤ M1) (hN1 : 0 ≤ N1) (hM2 : 0 ≤ M2) (hN2 : 0 ≤ N2)
    (c0 : ∀ x ∈ S, |c x| ≤ A0) (cz : zSemi α S c ≤ ENNReal.ofReal A1)
    (c10 : ∀ x ∈ S, |c1 x| ≤ A0) (c1z : zSemi α S c1 ≤ ENNReal.ofReal A1)
    (c20 : ∀ x ∈ S, |c2 x| ≤ A0) (c2z : zSemi α S c2 ≤ ENNReal.ofReal A1)
    (h10 : ∀ x ∈ S, |h1 x| ≤ M2) (h1z : zSemi α S h1 ≤ ENNReal.ofReal N2)
    (h20 : ∀ x ∈ S, |h2 x| ≤ M2) (h2z : zSemi α S h2 ≤ ENNReal.ofReal N2)
    (g0 : ∀ x ∈ S, |g x| ≤ M1) (gz : zSemi α S g ≤ ENNReal.ofReal N1)
    (e0 : ∀ x ∈ S, |e x| ≤ B0) (ez : zSemi α S e ≤ ENNReal.ofReal B1) :
    (∀ x ∈ S, |c x * (c1 x * h1 x + c2 x * h2 x) + g x * e x| ≤ 2*A0^2*M2 + M1*B0) ∧
    zSemi α S (fun x => c x * (c1 x * h1 x + c2 x * h2 x) + g x * e x) ≤
      ENNReal.ofReal (2*A0*(A0*N2 + A1*M2) + 2*A0*A1*M2 + (M1*B1 + N1*B0)) := by
  obtain ⟨p1, q1⟩ := zmul_bound hA0 hA1 hM2 hN2 c10 c1z h10 h1z
  obtain ⟨p2, q2⟩ := zmul_bound hA0 hA1 hM2 hN2 c20 c2z h20 h2z
  have p12 : ∀ x ∈ S, |c1 x * h1 x + c2 x * h2 x| ≤ 2*(A0*M2) := fun x hx => by
    have := abs_add_le (c1 x * h1 x) (c2 x * h2 x)
    linarith [p1 x hx, p2 x hx]
  have q12 : zSemi α S (fun x => c1 x * h1 x + c2 x * h2 x) ≤
      ENNReal.ofReal (2*(A0*N2 + A1*M2)) := by
    have := zadd_bound (by positivity) (by positivity) q1 q2
    rw [show 2*(A0*N2 + A1*M2) = (A0*N2 + A1*M2) + (A0*N2 + A1*M2) by ring]
    exact this
  obtain ⟨p3, q3⟩ := zmul_bound hA0 hA1 (by positivity) (by positivity) c0 cz p12 q12
  obtain ⟨p4, q4⟩ := zmul_bound hM1 hN1 hB0 hB1 g0 gz e0 ez
  refine ⟨fun x hx => ?_, ?_⟩
  · have := abs_add_le (c x * (c1 x * h1 x + c2 x * h2 x)) (g x * e x)
    have k3 := p3 x hx
    have k4 := p4 x hx
    nlinarith
  · have := zadd_bound (by positivity) (by positivity) q3 q4
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring

end CriticalCollapse.Gc229
