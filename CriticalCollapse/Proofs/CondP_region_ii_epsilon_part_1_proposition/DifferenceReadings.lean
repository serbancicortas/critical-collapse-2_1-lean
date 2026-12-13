module

public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.NCData.DifferenceOperators
import CriticalCollapse.Proofs.B0ChainA.NegativeChart
import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem EpsChainB NCData

set_option autoImplicit false

/-- The first strip uses derivatives of the selected solution on its full
physical development. On the strip image, the power Jacobian multiplies
both the first outgoing derivative and the outgoing derivative of the
incoming derivative. The latter is the mixed reading in frozen C¹. -/
theorem firstStrip_powerDerivativeReadings {D S : Set (ℝ × ℝ)} {b : ℝ}
    {f : ℝ × ℝ → ℝ} (hb : 0 < b) (hNeg : ∀ p ∈ S, p.2 < 0)
    (hSub : S ⊆ D) (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ 2 f D) :
    let F := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    let T := F '' S
    let w := fun q : ℝ × ℝ => (q.1, negativePowerChart b⁻¹ q.2)
    ∀ p ∈ S,
      let J := (b * (-p.2) ^ (b - 1))⁻¹
      partialU T (f ∘ w) (F p) = partialU D f p ∧
      partialV T (f ∘ w) (F p) = J * partialV D f p ∧
      partialV T (partialU T (f ∘ w)) (F p) =
        J * partialV D (partialU D f) p := by
  intro F T w p hp J
  have hfD := hf.differentiableOn (by norm_num)
  have hfuD := (Calc.contDiffOn_partialU (n := 1) hD hf).differentiableOn (by norm_num)
  have hRead (q : ℝ × ℝ) (hq : q ∈ S) :=
    negativePowerChart_partials hb hNeg hS hq ((hfD q (hSub hq)).mono hSub)
  have hU (q : ℝ × ℝ) (hq : q ∈ S) :
      partialU T (f ∘ w) (F q) = partialU D f q :=
    (hRead q hq).1.trans (Model2.partialU_subset hSub hS hq (hfD q (hSub hq)))
  have hV : partialV T (f ∘ w) (F p) = J * partialV D f p :=
    (hRead p hp).2.trans
      (congrArg (J * ·) (Model2.partialV_subset hSub hS hp (hfD p (hSub hp))))
  have hPull : EqOn (partialU T (f ∘ w)) (partialU D f ∘ w) T := by
    rintro _ ⟨q,hq,rfl⟩
    have hBack : w (F q) = q := Prod.ext rfl (negativePowerChart_inverse hb.ne' (hNeg q hq))
    simpa only [Function.comp_apply,hBack] using hU q hq
  refine ⟨hU p hp, hV, ?_⟩
  rw [Calc.partialV_congr hPull (mem_image_of_mem F hp)]
  exact (negativePowerChart_partials hb hNeg hS hp ((hfuD p (hSub hp)).mono hSub)).2.trans
    (congrArg (J * ·) (Model2.partialV_subset hSub hS hp (hfuD p (hSub hp))))

/-- The multiplier in the fixed difference operator takes the inverse
Jacobian of the integer background coordinate to the inverse Jacobian of
the perturbed real-power coordinate. -/
theorem firstStrip_differenceJacobian {n : ℕ} (hn : 4 ≤ n) {ε v : ℝ}
    (hv : v < 0) (hb : 0 < 1 - ((1 - ε) * b0c n)^2) :
    let a : ℝ := 1 / (2 * (n : ℝ))
    let b := 1 - ((1 - ε) * b0c n)^2
    vEpsFactor n ε (b0Vchart n v) * (a * (-v)^(a-1))⁻¹ =
      (b * (-v)^(b-1))⁻¹ := by
  intro a b
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < a := by dsimp [a]; positivity
  have hs := b0Par_c_sq n hn
  have hIndex : nEps n ε = 1 / (2 * b) := by
    unfold nEps
    dsimp only [b]
    rw [mul_pow, hs]
  have hRatio : nEps n ε / (n : ℝ) = a / b := by
    rw [hIndex]
    dsimp only [a]
    field_simp [show b ≠ 0 from ne_of_gt hb, ne_of_gt hn']
  have hExp : (1 - 1 / (2 * (n : ℝ))) * ε * (ε-2) = a-b := by
    dsimp only [b, a]
    rw [mul_pow, hs]
    ring
  unfold vEpsFactor
  rw [b0vOfV_b0Vchart hn hv, abs_of_neg hv, hRatio, hExp, mul_inv_rev, mul_inv_rev,
    ← Real.rpow_neg (neg_pos.mpr hv).le, ← Real.rpow_neg (neg_pos.mpr hv).le]
  calc
    _ = (a / b * a⁻¹) * ((-v)^(a-b) * (-v)^(-(a-1))) := by
      simp only [Real.rpow_eq_pow]
      ring
    _ = (-v)^(-(b-1)) * b⁻¹ := by
      rw [← Real.rpow_add (neg_pos.mpr hv), show a-b + -(a-1) = -(b-1) by ring,
        div_eq_mul_inv, mul_right_comm a, mul_inv_cancel₀ ha.ne', one_mul, mul_comm]

/-- Read the fixed common-chart comparisons in the two derivative domains
of the frozen statement. The background chart domain can be the whole
cone, including where the perturbed matching curve lies in Region I. -/
theorem firstStrip_frozenDifferenceReadings {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    {D S P : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hb : 0 < 1 - ((1 - ε) * b0c n)^2) (hNeg : ∀ p ∈ S, p.2 < 0)
    (hSub : S ⊆ D) (hD : UniqueDiffOn ℝ D) (hS : UniqueDiffOn ℝ S)
    (hP : UniqueDiffOn ℝ P) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g P) :
    let b := 1 - ((1 - ε) * b0c n)^2
    let F₀ := toUV n
    let F₁ := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    let T₀ := F₀ '' S
    let T₁ := F₁ '' S
    let f₀ := fun p : ℝ × ℝ => f (p.1, b0vOfV n p.2)
    let f₁ := f ∘ fun p : ℝ × ℝ => (p.1, negativePowerChart b⁻¹ p.2)
    T₀ ⊆ P → ∀ p ∈ S,
      differenceU T₀ f₀ g (F₀ p) = partialU T₁ f₁ (F₁ p) - partialU P g (F₀ p) ∧
      differenceV T₀ n ε f₀ g (F₀ p) = partialV T₁ f₁ (F₁ p) - partialV P g (F₀ p) ∧
      differenceV T₀ n ε (partialU T₀ f₀) (partialU T₀ g) (F₀ p) =
        partialV T₁ (partialU T₁ f₁) (F₁ p) - partialV P (partialU P g) (F₀ p) := by
  intro b F₀ F₁ T₀ T₁ f₀ f₁ hTP p hp
  let a : ℝ := 1 / (2 * (n : ℝ))
  have ha : 0 < a := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [a]; positivity
  let F := fun x : ℝ × ℝ => (x.1, negativePowerChart a x.2)
  let w := fun x : ℝ × ℝ => (x.1, negativePowerChart a⁻¹ x.2)
  have hF : EqOn F F₀ S := by
    intro x hx
    exact Prod.ext rfl (by
      simp only [F, F₀, toUV, negativePowerChart, b0Vchart, abs_of_neg (hNeg x hx), a])
  have hT : F '' S = T₀ := hF.image_eq
  have hU₀ : UniqueDiffOn ℝ T₀ := hT ▸
    (negativePowerChart_nullReparam ha hNeg 2).uniqueDiffOn_image (by norm_num) hS
  have hFw : EqOn (f ∘ w) f₀ T₀ := by
    rw [← hT]
    rintro _ ⟨x,hx,rfl⟩
    rw [hF hx]
    have hV := b0Vchart_neg (hNeg x hx) (n := n)
    have hae : a⁻¹ = 2 * (n : ℝ) := by dsimp only [a]; rw [one_div,inv_inv]
    dsimp [w, f₀, F₀, toUV, negativePowerChart, b0vOfV]
    rw [hae, abs_of_neg hV]
  have hUg : EqOn (partialU T₀ g) (partialU P g) T₀ :=
    fun q hq => Model2.partialU_subset hTP hU₀ hq (hg.differentiableOn (by norm_num) q (hTP hq))
  have hUf : EqOn (partialU T₀ (f ∘ w)) (partialU T₀ f₀) T₀ :=
    fun q hq => Calc.partialU_congr hFw hq
  have hq : F₀ p ∈ T₀ := mem_image_of_mem F₀ hp
  have hRead := firstStrip_powerDerivativeReadings ha hNeg hSub hD hS hf p hp
  change partialU (F '' S) (f ∘ w) (F p) = partialU D f p ∧
    partialV (F '' S) (f ∘ w) (F p) = (a * (-p.2)^(a-1))⁻¹ * partialV D f p ∧
    partialV (F '' S) (partialU (F '' S) (f ∘ w)) (F p) =
      (a * (-p.2)^(a-1))⁻¹ * partialV D (partialU D f) p at hRead
  rw [hF hp, hT] at hRead
  obtain ⟨hU,hV,hVU⟩ := hRead
  rw [hUf hq] at hU
  rw [Calc.partialV_congr hFw hq] at hV
  rw [Calc.partialV_congr hUf hq] at hVU
  obtain ⟨hU',hV',hVU'⟩ := firstStrip_powerDerivativeReadings hb hNeg hSub hD hS hf p hp
  have hBgV := Model2.partialV_subset hTP hU₀ hq (hg.differentiableOn (by norm_num) _ (hTP hq))
  have hBgVU := Model2.partialV_subset hTP hU₀ hq
    ((Calc.contDiffOn_partialU (n := 1) hP hg).differentiableOn (by norm_num) _ (hTP hq))
  have hJ : vEpsFactor n ε (F₀ p).2 * (a * (-p.2)^(a-1))⁻¹ =
      (b * (-p.2)^(b-1))⁻¹ := firstStrip_differenceJacobian hn (hNeg p hp) hb
  refine ⟨?_, ?_, ?_⟩
  · rw [differenceU, hU, hU', hUg hq]
  · rw [differenceV, hV, hV', hBgV, ← mul_assoc, hJ]
  · rw [differenceV, hVU, hVU', Calc.partialV_congr hUg hq, hBgVU, ← mul_assoc, hJ]

end CriticalCollapse.Cond
