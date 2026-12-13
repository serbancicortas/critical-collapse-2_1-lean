module

public import CriticalCollapse.Proofs.Riia291.EnergyCalculus

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1691–1734): exact squared monomial weights. -/
lemma monomial_weighted_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b d : ℝ) :
    x ^ (-d) * (x ^ a * y ^ b) ^ 2 = x ^ (2 * a - d) * y ^ (2 * b) := by
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hy.le]
  norm_num
  rw [← mul_assoc, ← Real.rpow_add hx]
  congr 1 <;> congr 1 <;> ring

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1700–1706, L.1663–1675): weighted Cauchy–Schwarz
against any model monomial, evaluated on the frozen source integration domain. -/
lemma weighted_model_product {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K A δ a b d : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (regionIIRect n c Λ uIn u V))
    (hF : regionIntegral n c Λ u V (fun q => |q.1| ^ d * f q ^ 2) ≤ A * |u| ^ δ)
    (hb : -1 < 2 * b) (he : -1 < 2 * a - d + (2 - alphaC c) * (2 * b + 1)) :
    regionIntegral n c Λ u V (fun q => |q.1| ^ a * |q.2| ^ b * |f q|) ≤
      ((A + K ^ (2 * b + 1) /
        ((2 * b + 1) * (2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1))) / 2) *
      |u| ^ ((δ + (2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1)) / 2) := by
  let D := regionIIRect n c Λ uIn u V
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  let g : ℝ × ℝ → ℝ := fun q => |q.1| ^ a * |q.2| ^ b
  have hg : ContinuousOn g D := (power_fst_continuous hneg a).mul (power_snd_continuous hnegV b)
  have hG := model_integral_bound hn hc hΛ hp hnd hK hVC hb he
  have hG' : regionIntegral n c Λ u V (fun q => |q.1| ^ (-d) * g q ^ 2) ≤
      (K ^ (2 * b + 1) / ((2 * b + 1) *
        (2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1))) *
      |u| ^ (2 * a - d + (2 - alphaC c) * (2 * b + 1) + 1) := by
    convert hG using 1
    unfold regionIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro W hW
    have hq := hgeom.2.2.2.2 t ht W hW
    exact monomial_weighted_sq (abs_pos.mpr (hneg (t, W) hq).ne)
      (abs_pos.mpr (hnegV (t, W) hq).ne) a b d
  have H := weighted_product_le hn hc hΛ hp hnd hf hg hF hG'
  convert H using 1
  unfold regionIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  apply intervalIntegral.integral_congr
  intro W hW
  dsimp [g]
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) a),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg W) b)]
  ring

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1691–1695, L.1651–1652, L.1670):
A1 and A2 give every mixed monomial product whose converted incoming square
has weight at least c². Constants are independent of both bootstrap exponents. -/
lemma outgoing_monomial_product {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ₁ δ₂ a b : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eU eV : ℝ × ℝ → ℝ}
    (heU : ContinuousOn eU (regionIIRect n c Λ uIn u V))
    (heV : ContinuousOn eV (regionIIRect n c Λ uIn u V))
    (hA1 : regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ₁)
    (hA2 : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂)
    (hb : 0 ≤ b) (ha : c ^ 2 ≤ 2 * a + 1 + (2 - alphaC c) * (2 * b)) :
    regionIntegral n c Λ u V (fun q => |q.1| ^ a * |q.2| ^ b * |eU q * eV q|) ≤
      ((1 + K ^ (2 * b) * K) / 2) *
      |u| ^ ((δ₁ + (δ₂ + (2 * a + 1) + (2 - alphaC c) * (2 * b) - c ^ 2 + 2 - alphaC c)) / 2) := by
  let D := regionIIRect n c Λ uIn u V
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  let g : ℝ × ℝ → ℝ := fun q => (|q.1| ^ a * |q.2| ^ b) * eU q
  have hg : ContinuousOn g D :=
    ((power_fst_continuous hneg a).mul (power_snd_continuous hnegV b)).mul heU
  have hG := incoming_monomial_square hn hc hΛ hp hnd hK hVC heU hA2
    (show 0 ≤ 2 * b by linarith) ha
  have hG' : regionIntegral n c Λ u V (fun q => |q.1| ^ (-(-1 : ℝ)) * g q ^ 2) ≤
      (K ^ (2 * b) * K) *
        |u| ^ (δ₂ + (2 * a + 1) + (2 - alphaC c) * (2 * b) - c ^ 2 + 2 - alphaC c) := by
    convert hG using 1
    unfold regionIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro W hW
    have hq := hgeom.2.2.2.2 t ht W hW
    dsimp [g]
    rw [mul_pow]
    have hm := monomial_weighted_sq (abs_pos.mpr (hneg (t, W) hq).ne)
      (abs_pos.mpr (hnegV (t, W) hq).ne) a b (-1)
    rw [← mul_assoc, hm, show 2 * a - (-1 : ℝ) = 2 * a + 1 by ring]
  have hF : regionIntegral n c Λ u V (fun q => |q.1| ^ (-1 : ℝ) * eV q ^ 2) ≤ 1 * |u| ^ δ₁ := by
    simpa only [Real.rpow_neg_one, one_mul] using hA1
  have H := weighted_product_le hn hc hΛ hp hnd heV hg hF hG'
  convert H using 1
  unfold regionIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  apply intervalIntegral.integral_congr
  intro W hW
  dsimp [g]
  simp only [abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) a),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg W) b)]
  ring

end CriticalCollapse.Riia291
