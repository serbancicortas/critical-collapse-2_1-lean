module

public import CriticalCollapse.Proofs.Riia291.EnergyCalculus

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1705): A1 controls every stronger outgoing monomial square, with
an explicit source-curve coefficient and the exact resulting power. -/
lemma outgoing_monomial_square {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ a b : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eV : ℝ × ℝ → ℝ} (heV : ContinuousOn eV (regionIIRect n c Λ uIn u V))
    (hA1 : regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ)
    (hb : 0 ≤ b) (ha : 0 ≤ a + (2 - alphaC c) * b + 1) :
    regionIntegral n c Λ u V (fun q => |q.1| ^ a * |q.2| ^ b * eV q ^ 2) ≤
      K ^ b * |u| ^ (δ + a + (2 - alphaC c) * b + 1) := by
  let D := regionIIRect n c Λ uIn u V
  let s := a + (2 - alphaC c) * b + 1
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  have hu0 : u < 0 := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1
  have hpoint (q : ℝ × ℝ) (hq : q ∈ D) :
      |q.1| ^ a * |q.2| ^ b * eV q ^ 2 ≤
      (K ^ b * |u| ^ s) * (|q.1|⁻¹ * eV q ^ 2) := by
    have hx : 0 < |q.1| := abs_pos.mpr (hneg q hq).ne
    have hle : |q.1| ≤ |u| := by
      rw [abs_of_neg (hneg q hq), abs_of_neg hu0]
      linarith only [hq.2.1]
    have hpow := Real.rpow_le_rpow hx.le hle ha
    have hweight : |q.1| ^ (a + (2 - alphaC c) * b) = |q.1| ^ s * |q.1|⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
      congr 1
      dsimp [s]
      ring
    calc
      _ ≤ (K ^ b * |q.1| ^ (a + (2 - alphaC c) * b)) * eV q ^ 2 :=
        mul_le_mul_of_nonneg_right (monomial_le_u_power hn hc hΛ hp hnd hK hVC hb hq)
          (sq_nonneg (eV q))
      _ = (K ^ b * |q.1| ^ s) * (|q.1|⁻¹ * eV q ^ 2) := by rw [hweight]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hK.le _))
        (mul_nonneg (inv_nonneg.mpr hx.le) (sq_nonneg _))
  have hmono := Eii303.regionIIRect_iterated_u_mono hn hc hΛ hp hnd
    (((power_fst_continuous hneg a).mul (power_snd_continuous hnegV b)).mul (heV.pow 2))
    (continuousOn_const.mul
      (((continuous_abs.comp continuous_fst).continuousOn.inv₀
        (fun q hq => (abs_pos.mpr (hneg q hq).ne).ne')).mul (heV.pow 2))) hpoint
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Function.comp_apply] at hmono
  rw [iterated_const_mul n c Λ u V (K ^ b * |u| ^ s)
    (fun q => |q.1|⁻¹ * eV q ^ 2)] at hmono
  calc
    _ ≤ (K ^ b * |u| ^ s) * regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) := hmono
    _ ≤ (K ^ b * |u| ^ s) * |u| ^ δ :=
      mul_le_mul_of_nonneg_left hA1 (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr hu0.ne)]
      congr 2
      dsimp [s]
      ring

/-- Graph node P:main-proposition-region-ii#improve-A1-dV-energy
(arXiv v1 L.1705): the outgoing square in the second error term, exactly as displayed. -/
lemma improveA1DV_energy_second_error_square {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn u V K δ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eV : ℝ × ℝ → ℝ} (heV : ContinuousOn eV (regionIIRect n c Λ uIn u V))
    (hA1 : regionIntegral n c Λ u V (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ) :
    regionIntegral n c Λ u V (fun q => |q.1| ^ (c ^ 2) * eV q ^ 2) ≤
      |u| ^ (δ + c ^ 2 + 1) := by
  have H := outgoing_monomial_square (a := c ^ 2) (b := 0)
    hn hc hΛ hp hnd hK hVC heV hA1 (by norm_num) (by nlinarith [sq_nonneg c])
  simpa only [Real.rpow_zero, mul_one, mul_zero, add_zero, one_mul] using H

end CriticalCollapse.Riia291
