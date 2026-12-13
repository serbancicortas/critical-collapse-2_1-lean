module

public import CriticalCollapse.Proofs.Gc217.ConeInverse

@[expose] public section

/-!
# Second derivative of the inverse cone gauge (CTX-GC(c))

Source: L.705-706 (proof step 5: `(d∘χ)″ = d″(χ)χ′² + d′(χ)χ″`,
`χ := Ψ⁻¹`). With `q(x) = χ′(u₁+x) = Ψ′(χ(u₁+x))⁻¹`, the within-interval derivative is
`q′ = −Ψ″(χ)·q³`.
-/

namespace CriticalCollapse.Gc217

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open scoped ENNReal

/-- CTX-GC(c), inverse gauge second jet: on `[0,len]`,
`q(x) = Ψ′(χ(u₁+x))⁻¹` has within-interval derivative `q₂(x) = −Ψ″(χ(u₁+x))·q(x)³`,
`|q₂| ≤ 2G(K/2)³`, and if `|Ψ‴| ≤ S₃` on `[u₁,u₁+ℓ]` then `q₂` is Lipschitz with constant
`S₃(K/2)(K/2)³ + 2G·3(K/2)²·Lq`, `Lq = (K²/4)(2G)(K/2)` (`G = |geometryBound K a |Λ||`). -/
theorem coneInverse_second {Λ R a K u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    let Ψ := coneGauge r u₁ ℓ
    let I := Icc u₁ (u₁+ℓ)
    let χ := Function.invFunOn Ψ I
    let len := cnConeLength r u₁ ℓ
    let q := fun x => (derivWithin Ψ I (χ (u₁+x)))⁻¹
    let q2 := fun x => -(derivWithin (derivWithin Ψ I) I (χ (u₁+x))) * (q x)^3
    let G := |geometryBound K a (|Λ|)|
    (∀ x ∈ Icc 0 len, HasDerivWithinAt q (q2 x) (Icc 0 len) x) ∧
    (∀ x ∈ Icc 0 len, |q2 x| ≤ 2*G*(K/2)^3) ∧
    (∀ S3 : ℝ, (∀ t ∈ I, |derivWithin (derivWithin (derivWithin Ψ I) I) I t| ≤ S3) →
      ∀ x ∈ Icc 0 len, ∀ y ∈ Icc 0 len,
        |q2 x - q2 y| ≤ (S3*(K/2)*(K/2)^3 + 2*G*(3*(K/2)^2)*(K^2/4*(2*G)*(K/2))) * |x-y|) := by
  intro Ψ I χ len q q2 G
  obtain ⟨hlen0, -, -, hmap, -, hχd, hqb, hqlip, hbi⟩ := coneInverse_facts hdev hb hℓ hsub
  have hcb : u₁ < u₁+ℓ := by linarith
  have hK : 0 < K := by
    have hp := hsub (show (u₁,u₁) ∈ centreTriangle u₁ (u₁+ℓ) from ⟨le_rfl,le_rfl,hcb.le⟩)
    exact (hdev.2.2.2.2.2.1.2.2.2.2.2.1 _ hp.2.2.2).trans_le (hb.lapseUpper _ hp)
  have hG : 0 ≤ G := abs_nonneg _
  obtain ⟨hΨc, -, hd1, hd2⟩ := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  change ContDiffOn ℝ 3 Ψ I at hΨc
  change ∀ t ∈ I, derivWithin Ψ I t = 2*partialV D r (t,t) ∧
      2/K ≤ derivWithin Ψ I t ∧ derivWithin Ψ I t ≤ 2*K at hd1
  change ∀ t ∈ I, derivWithin (derivWithin Ψ I) I t = 2*partialV D (partialV D (r)) (t,t) ∧
      |derivWithin (derivWithin Ψ I) I t| ≤ 2*G at hd2
  have hχI : ∀ x ∈ Icc 0 len, χ (u₁+x) ∈ I := by
    intro x hx
    have := hmap hx
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hΨ1d : ∀ t ∈ I, HasDerivWithinAt (derivWithin Ψ I) (derivWithin (derivWithin Ψ I) I t) I t := by
    intro t ht
    have hh := jet_hasDeriv hcb hΨc (j := 1) (by norm_num) ht
    simpa only [iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hh
  have hΨ2d : ∀ t ∈ I, HasDerivWithinAt (derivWithin (derivWithin Ψ I) I)
      (derivWithin (derivWithin (derivWithin Ψ I) I) I t) I t := by
    intro t ht
    have hh := jet_hasDeriv hcb hΨc (j := 2) (by norm_num) ht
    simpa only [iteratedDerivWithin_one, iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hh
  -- the map x ↦ χ(u₁+x) into I, with derivative q
  have hχ'd : ∀ x ∈ Icc 0 len, HasDerivWithinAt (fun x => χ (u₁+x)) (q x) (Icc 0 len) x := by
    intro x hx
    have hh := (hχd x hx).add_const u₁
    simpa only [sub_add_cancel] using hh
  have hmapI : MapsTo (fun x => χ (u₁+x)) (Icc 0 len) I := fun x hx => hχI x hx
  have hApos : ∀ x ∈ Icc 0 len, 0 < derivWithin Ψ I (χ (u₁+x)) := fun x hx =>
    (by positivity : (0:ℝ) < 2/K).trans_le (hd1 _ (hχI x hx)).2.1
  have hderiv : ∀ x ∈ Icc 0 len, HasDerivWithinAt q (q2 x) (Icc 0 len) x := by
    intro x hx
    have hA := (hΨ1d _ (hχI x hx)).comp x (hχ'd x hx) hmapI
    have hinv := hA.inv (hApos x hx).ne'
    have hinv' : HasDerivWithinAt q (-(derivWithin (derivWithin Ψ I) I (χ (u₁+x)) * q x) /
        (derivWithin Ψ I (χ (u₁+x)))^2) (Icc 0 len) x := hinv
    have heq : q2 x = -(derivWithin (derivWithin Ψ I) I (χ (u₁+x)) * q x) /
        (derivWithin Ψ I (χ (u₁+x)))^2 := by
      have hne := (hApos x hx).ne'
      simp only [q2, q]
      field_simp
    rw [heq]
    exact hinv'
  have hq2b : ∀ x ∈ Icc 0 len, |q2 x| ≤ 2*G*(K/2)^3 := by
    intro x hx
    simp only [q2, abs_mul, abs_neg, abs_pow]
    have hq := hqb x hx
    have hq0 : 0 ≤ q x := (by positivity : (0:ℝ) ≤ (2*K)⁻¹).trans hq.1
    rw [abs_of_nonneg hq0]
    exact mul_le_mul (hd2 _ (hχI x hx)).2 (pow_le_pow_left₀ hq0 hq.2 3) (by positivity) (by positivity)
  refine ⟨hderiv, hq2b, ?_⟩
  intro S3 hS3 x hx y hy
  have hS30 : 0 ≤ S3 := (abs_nonneg _).trans (hS3 u₁ ⟨le_rfl, hcb.le⟩)
  have hqx := hqb x hx
  have hqy := hqb y hy
  have hqx0 : 0 ≤ q x := (by positivity : (0:ℝ) ≤ (2*K)⁻¹).trans hqx.1
  have hqy0 : 0 ≤ q y := (by positivity : (0:ℝ) ≤ (2*K)⁻¹).trans hqy.1
  -- Lipschitz of Ψ″ along χ
  have hχlip : |χ (u₁+x) - χ (u₁+y)| ≤ K/2 * |x-y| := by
    have := (hbi x hx y hy).2
    rwa [show χ (u₁+x) - u₁ - (χ (u₁+y) - u₁) = χ (u₁+x) - χ (u₁+y) by ring] at this
  have hP2 : |derivWithin (derivWithin Ψ I) I (χ (u₁+x)) - derivWithin (derivWithin Ψ I) I (χ (u₁+y))|
      ≤ S3 * (K/2 * |x-y|) :=
    (lipschitz_of_deriv_bound hΨ2d hS3 (hχI x hx) (hχI y hy)).trans
      (mul_le_mul_of_nonneg_left hχlip hS30)
  have hqL : |q x - q y| ≤ K^2/4*(2*G)*(K/2) * |x-y| := hqlip x hx y hy
  have hcube : |q x ^ 3 - q y ^ 3| ≤ 3*(K/2)^2 * |q x - q y| := by
    have he : q x ^ 3 - q y ^ 3 = (q x - q y)*(q x ^ 2 + q x * q y + q y ^ 2) := by ring
    rw [he, abs_mul, mul_comm]
    have h1 : |q x ^ 2 + q x * q y + q y ^ 2| ≤ 3*(K/2)^2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [hqx.2, hqy.2]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have he : q2 x - q2 y =
      -((derivWithin (derivWithin Ψ I) I (χ (u₁+x)) - derivWithin (derivWithin Ψ I) I (χ (u₁+y))) *
        q x ^ 3) - derivWithin (derivWithin Ψ I) I (χ (u₁+y)) * (q x ^ 3 - q y ^ 3) := by
    simp only [q2]; ring
  rw [he]
  have hqx3 : |q x ^ 3| ≤ (K/2)^3 := by
    rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ hqx0 hqx.2 3
  have t1 : |(derivWithin (derivWithin Ψ I) I (χ (u₁+x)) - derivWithin (derivWithin Ψ I) I (χ (u₁+y))) *
      q x ^ 3| ≤ S3 * (K/2 * |x-y|) * (K/2)^3 := by
    rw [abs_mul]; exact mul_le_mul hP2 hqx3 (abs_nonneg _) (by positivity)
  have t2 : |derivWithin (derivWithin Ψ I) I (χ (u₁+y)) * (q x ^ 3 - q y ^ 3)| ≤
      2*G * (3*(K/2)^2 * (K^2/4*(2*G)*(K/2) * |x-y|)) := by
    rw [abs_mul]
    exact mul_le_mul (hd2 _ (hχI y hy)).2 (hcube.trans (mul_le_mul_of_nonneg_left hqL (by positivity)))
      (abs_nonneg _) (by positivity)
  have h3 := abs_sub (-((derivWithin (derivWithin Ψ I) I (χ (u₁+x)) -
      derivWithin (derivWithin Ψ I) I (χ (u₁+y))) * q x ^ 3))
    (derivWithin (derivWithin Ψ I) I (χ (u₁+y)) * (q x ^ 3 - q y ^ 3))
  rw [abs_neg] at h3
  have e1 : S3 * (K/2 * |x-y|) * (K/2)^3 + 2*G * (3*(K/2)^2 * (K^2/4*(2*G)*(K/2) * |x-y|)) =
      (S3*(K/2)*(K/2)^3 + 2*G*(3*(K/2)^2)*(K^2/4*(2*G)*(K/2))) * |x-y| := by ring
  linarith

end CriticalCollapse.Gc217
