module

public import CriticalCollapse.Proofs.Riia291.EnergyCalculus

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1716–1717): integrating the outgoing A1 flux controls a weaker
u-weight. The coefficient uses a fixed lower bound on δ₁, and is therefore
independent of δ₁ itself. -/
lemma outgoing_flux_weighted_square {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V δ δlo a : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {eV : ℝ × ℝ → ℝ} (heV : ContinuousOn eV (regionIIRect n c Λ uIn u V))
    (hFlux : ∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))),
      (∫ W in coordV n (vCurve c Λ t)..V, eV (t, W) ^ 2) ≤ |t| ^ δ)
    (hδ : δlo ≤ δ) (ha : 0 < δlo + a + 1) :
    regionIntegral n c Λ u V (fun q => |q.1| ^ a * eV q ^ 2) ≤
      (δlo + a + 1)⁻¹ * |u| ^ (δ + a + 1) := by
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  let z := uCurve c Λ (-|V| ^ (2 * n))
  have hub : u < z := Eii303.regionIIRect_endpoints_lt hn hc hΛ hp hnd
  have hz : z < 0 := by
    have hV := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.2.2
    exact SmallB151.uCurve_neg hΛ.ne (neg_neg_of_pos (pow_pos (abs_pos.mpr hV.ne) _)).ne
  have hcont := (power_fst_continuous hneg a).mul (heV.pow 2)
  have houter := (Eii303.regionIIRect_fubini_swap hn hc hΛ hp hnd hcont).2.1
  have hmodel : ContinuousOn (fun t : ℝ => |t| ^ (a + δ)) (Icc u z) :=
    continuous_abs.continuousOn.rpow_const fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hz).ne)
  have hpoint (t : ℝ) (ht : t ∈ Icc u z) :
      (∫ W in coordV n (vCurve c Λ t)..V, |t| ^ a * eV (t, W) ^ 2) ≤ |t| ^ (a + δ) := by
    rw [intervalIntegral.integral_const_mul, Real.rpow_add (abs_pos.mpr (ht.2.trans_lt hz).ne)]
    exact mul_le_mul_of_nonneg_left (hFlux t ht) (Real.rpow_nonneg (abs_nonneg t) _)
  have hi := intervalIntegral.integral_mono_on hub.le houter
    (hmodel.intervalIntegrable_of_Icc hub.le) hpoint
  have hpw := Rii283.negative_power_integral_le (q := -(a + δ))
    (by linarith) hub.le hz
  simp only [neg_neg, sub_neg_eq_add] at hpw
  have heq : 1 + (a + δ) = δ + a + 1 := by ring
  rw [heq] at hpw
  have hpos : 0 < δ + a + 1 := by linarith
  have hinv : (δ + a + 1)⁻¹ ≤ (δlo + a + 1)⁻¹ := inv_anti₀ ha (by linarith)
  calc
    _ ≤ ∫ t in u..z, |t| ^ (a + δ) := hi
    _ ≤ |u| ^ (δ + a + 1) / (δ + a + 1) := hpw
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (abs_nonneg u) _)

/-- Graph node P:main-proposition-region-ii#improve-A2-du-energy
(arXiv v1 L.1716–1717): the first bulk term, including its exact source exponent,
from A1 on all outgoing slices and A2 on all incoming slices. -/
lemma improveA2Du_energy_first_bulk {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ₁ δ₂ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eU eV : ℝ × ℝ → ℝ}
    (heU : ContinuousOn eU (regionIIRect n c Λ uIn u V))
    (heV : ContinuousOn eV (regionIIRect n c Λ uIn u V))
    (hFlux : ∀ t ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))),
      (∫ W in coordV n (vCurve c Λ t)..V, eV (t, W) ^ 2) ≤ |t| ^ δ₁)
    (hA2 : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂)
    (hδ₁ : 2 - alphaC c < δ₁) :
    regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) ≤
      (((c ^ 2 + 1 - alphaC c)⁻¹ + K) / 2) *
        |u| ^ ((δ₁ + δ₂ + c ^ 2 + 1 - alphaC c) / 2) := by
  have hq := Eiib299.csq_bounds_of_eq hn hc
  have hmargin : 0 < c ^ 2 + 1 - alphaC c := by
    unfold alphaC
    nlinarith [mul_pos (show 0 < 1 - c ^ 2 by linarith [hq.2.1])
      (show 0 < c ^ 2 + 1 by nlinarith [sq_nonneg c])]
  let D := regionIIRect n c Λ uIn u V
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  let g : ℝ × ℝ → ℝ := fun q => |q.1| ^ (c ^ 2 - 1) * eU q
  have hg : ContinuousOn g D := (power_fst_continuous hneg (c ^ 2 - 1)).mul heU
  have hF := outgoing_flux_weighted_square hn hc hΛ hp hnd heV hFlux hδ₁.le
    (show 0 < (2 - alphaC c) + (c ^ 2 - 2) + 1 by linarith)
  have hF' : regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2 - 2) * eV q ^ 2) ≤
      (c ^ 2 + 1 - alphaC c)⁻¹ * |u| ^ (δ₁ + c ^ 2 - 1) := by
    have he1 : (2 - alphaC c) + (c ^ 2 - 2) + 1 = c ^ 2 + 1 - alphaC c := by ring
    have he2 : δ₁ + (c ^ 2 - 2) + 1 = δ₁ + c ^ 2 - 1 := by ring
    simpa only [he1, he2] using hF
  have hG := incoming_bulk_energy hn hc hΛ hp hnd hK hVC heU hA2
  have hG' : regionIntegral n c Λ u V (fun q => |q.1| ^ (-(c ^ 2 - 2)) * g q ^ 2) ≤
      K * |u| ^ (δ₂ + 2 - alphaC c) := by
    convert hG using 1
    unfold regionIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro W hW
    have ht0 : 0 < |t| := abs_pos.mpr (hneg (t, W) (hgeom.2.2.2.2 t ht W hW)).ne
    dsimp [g]
    rw [mul_pow, ← Real.rpow_mul_natCast ht0.le, ← mul_assoc, ← Real.rpow_add ht0]
    congr 2
    ring
  have H := weighted_product_le hn hc hΛ hp hnd heV hg hF' hG'
  have hexp : ((δ₁ + c ^ 2 - 1) + (δ₂ + 2 - alphaC c)) / 2 =
      (δ₁ + δ₂ + c ^ 2 + 1 - alphaC c) / 2 := by ring
  rw [hexp] at H
  convert H using 1
  unfold regionIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  apply intervalIntegral.integral_congr
  intro W hW
  dsimp [g]
  simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  ring

end CriticalCollapse.Riia291
