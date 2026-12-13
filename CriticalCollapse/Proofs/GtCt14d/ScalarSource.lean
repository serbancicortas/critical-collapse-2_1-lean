module

public import CriticalCollapse.Proofs.GtCt14d.RegularizedRadius

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b S0R SmallSet2.Unique

/-- Graph node GT-CT-14 (proof L.347,356): inverse rule for within-domain partials. -/
theorem pd_inv {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D) (d : Bool) {p : ℝ × ℝ} (hp : p ∈ D) (h0 : f p ≠ 0) :
    pd D d (fun q => (f q)⁻¹) p = -(f p)⁻¹ * (f p)⁻¹ * pd D d f p := by
  have h := ((hasDerivAt_inv h0).comp_hasFDerivWithinAt p
    (hf p hp).hasFDerivWithinAt).fderivWithin (hu p hp)
  change fderivWithin ℝ (fun q => (f q)⁻¹) D p = _ at h
  cases d <;> simp [pd, partialU, partialV, h, pow_two, mul_assoc]

/-- Graph node GT-CT-14 (proof L.347,356): the scalar source differentiated in either
coordinate, with all derivatives taken within the triangle. -/
theorem pd_scalarSource {t₀ δ : ℝ} (hδ : 0 < δ) {X : Triple}
    (hr : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ)) (hf : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hR : ∀ q ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 q) (d : Bool) {p : ℝ × ℝ}
    (hp : p ∈ deltaJ t₀ δ) :
    let D := deltaJ t₀ δ
    let R := loc4R t₀ δ X.1
    pd D d (scalarSource t₀ δ X) p =
      -(R p)⁻¹ * (R p)⁻¹ * pd D d R p *
        (-partialU D R p * partialU D X.2.2 p + partialV D R p * partialV D X.2.2 p) +
      (R p)⁻¹ * (-(pd D d (partialU D R) p * partialU D X.2.2 p +
        partialU D R p * pd D d (partialU D X.2.2) p) +
        (pd D d (partialV D R) p * partialV D X.2.2 p +
          partialV D R p * pd D d (partialV D X.2.2) p)) := by
  intro D R
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hRc : ContDiffOn ℝ 2 R D := (loc4Prod_R t₀ hδ 2 hr).1
  have dR := hRc.differentiableOn two_ne_zero
  have dRU : DifferentiableOn ℝ (partialU D R) D := (pd_contDiffOn hu hRc true).differentiableOn one_ne_zero
  have dRV : DifferentiableOn ℝ (partialV D R) D := (pd_contDiffOn hu hRc false).differentiableOn one_ne_zero
  have dfU : DifferentiableOn ℝ (partialU D X.2.2) D := (pd_contDiffOn hu hf true).differentiableOn one_ne_zero
  have dfV : DifferentiableOn ℝ (partialV D X.2.2) D := (pd_contDiffOn hu hf false).differentiableOn one_ne_zero
  have en : EqOn (scalarSource t₀ δ X)
      (fun q => (R q)⁻¹ * (partialV D R q * partialV D X.2.2 q -
        partialU D R q * partialU D X.2.2 q)) D := fun q _ => by
    dsimp [scalarSource, R]; ring
  simp only [pd_congr d en hp, pd_mul hu
    (f := fun q => (R q)⁻¹)
    (g := fun q => partialV D R q * partialV D X.2.2 q - partialU D R q * partialU D X.2.2 q) (dR.inv (fun q hq => (hR q hq).ne'))
    ((dRV.mul dfV).sub (dRU.mul dfU)) d hp, pd_inv hu dR d hp (hR p hp).ne',
    pd_sub hu d (f := fun q => partialV D R q * partialV D X.2.2 q)
      (g := fun q => partialU D R q * partialU D X.2.2 q) (dRV.mul dfV) (dRU.mul dfU) hp,
    pd_mul hu dRV dfV d hp, pd_mul hu dRU dfU d hp]
  ring

/-- Graph node GT-CT-14 (proof L.347): on the ball, `|N| ≤ 4M(‖F‖+δ/2)ρ`. -/
theorem ball_scalarSource_abs {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hMδ : M * δ ^ 2 ≤ 2) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ) :
    |scalarSource t₀ δ X p| ≤ 4 * M * (fC2Norm t₀ δ F + δ / 2) * p.1 := by
  set D := deltaJ t₀ δ
  set K := fC2Norm t₀ δ F + δ / 2
  have hK : 0 ≤ K := add_nonneg (fC2Norm_nonneg t₀ δ F) (by linarith)
  have hM := ball_M_nonneg hδ hX
  have bR := ball_R_inv_abs hδ hMδ hX hp
  have bU := ball_R_pd hδ hX true hp
  have bV := ball_R_pd hδ hX false hp
  have bf : ∀ d, |pd D d X.2.2 p| ≤ K := fun d =>
    (ball_scalar_pd hδ hF hX d hp).trans (by dsimp [K]; linarith [hp.2.1])
  have bu : |partialU D (loc4R t₀ δ X.1) p * partialU D X.2.2 p| ≤ M * p.1 * K := by
    rw [abs_mul]; exact mul_le_mul bU (bf true) (abs_nonneg _) (mul_nonneg hM hp.1)
  have bv : |partialV D (loc4R t₀ δ X.1) p * partialV D X.2.2 p| ≤ M * p.1 * K := by
    rw [abs_mul]; exact mul_le_mul bV (bf false) (abs_nonneg _) (mul_nonneg hM hp.1)
  change |(loc4R t₀ δ X.1 p)⁻¹ * (-partialU D (loc4R t₀ δ X.1) p * partialU D X.2.2 p +
    partialV D (loc4R t₀ δ X.1) p * partialV D X.2.2 p)| ≤ _
  rw [abs_mul]
  have hb : |-partialU D (loc4R t₀ δ X.1) p * partialU D X.2.2 p +
      partialV D (loc4R t₀ δ X.1) p * partialV D X.2.2 p| ≤ 2 * (M * p.1 * K) := by
    simp only [neg_mul]
    have hh := abs_add_le (-partialU D (loc4R t₀ δ X.1) p * partialU D X.2.2 p)
      (partialV D (loc4R t₀ δ X.1) p * partialV D X.2.2 p)
    rw [neg_mul, abs_neg] at hh
    linarith
  have hh := mul_le_mul bR hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  convert hh using 1; ring

end CriticalCollapse.GtCt14
