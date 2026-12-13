module

public import CriticalCollapse.Proofs.RiiX2.Power

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set MeasureTheory

/-- The positive-magnitude C-curve in L1294-CLOSE §4 L.110–112:
|u_C(V)|=c0 |V|^(1/β), from the explicit real-m power law there. -/
noncomputable def powerCurve (c0 β y : ℝ) : ℝ := c0 * y ^ (1 / β)

/-- Graph node L94-K (§4): inserting the curve lower bound into the
weighted inner estimate supplies the integrable y power. -/
theorem l94K_innerCurveBound {e κ β c0 X y l : ℝ}
    (hκ : 0 < κ) (hp : 0 ≤ e + 1 + κ) (hc : 0 < c0) (hy : 0 < y)
    (hlo : c0 * y ^ (1 / β) ≤ l) (hlX : l ≤ X) :
    (∫ x in l..X, x ^ e) ≤
      (c0 ^ (-κ) / κ) * X ^ (e + 1 + κ) * y ^ (-κ / β) := by
  have hbase : 0 < c0 * y ^ (1 / β) := mul_pos hc (Real.rpow_pos_of_pos hy _)
  have hl : 0 < l := hbase.trans_le hlo
  have hpow := Real.rpow_le_rpow_of_nonpos hbase hlo (neg_nonpos.mpr hκ.le)
  have heq : (c0 * y ^ (1 / β)) ^ (-κ) = c0 ^ (-κ) * y ^ (-κ / β) := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le]
    congr 2
    ring
  rw [heq] at hpow
  calc
    (∫ x in l..X, x ^ e) ≤ X ^ (e + 1 + κ) * l ^ (-κ) / κ :=
      l94K_innerPower hκ hp hl hlX
    _ ≤ X ^ (e + 1 + κ) * (c0 ^ (-κ) * y ^ (-κ / β)) / κ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (hl.trans_le hlX).le _)) hκ.le
    _ = _ := by ring

/-- Graph node L94-K (§4): the powered inner estimate; ρ=1/2 is the
square-root case and ρ=1 is the ordinary double integral. -/
theorem l94K_innerCurvePower {e κ β c0 X y l ρ : ℝ}
    (hκ : 0 < κ) (hp : 0 ≤ e + 1 + κ) (hc : 0 < c0) (hy : 0 < y)
    (hlo : c0 * y ^ (1 / β) ≤ l) (hlX : l ≤ X) (hρ : 0 ≤ ρ) :
    (∫ x in l..X, x ^ e) ^ ρ ≤
      (c0 ^ (-κ) / κ) ^ ρ * X ^ ((e + 1 + κ) * ρ) * y ^ (-κ * ρ / β) := by
  have hl : 0 < l := (mul_pos hc (Real.rpow_pos_of_pos hy _)).trans_le hlo
  have hX : 0 < X := hl.trans_le hlX
  have hnonneg : 0 ≤ ∫ x in l..X, x ^ e :=
    intervalIntegral.integral_nonneg hlX (fun x hx => Real.rpow_nonneg (hl.le.trans hx.1) _)
  have hb := Real.rpow_le_rpow hnonneg (l94K_innerCurveBound hκ hp hc hy hlo hlX) hρ
  convert hb using 1
  rw [Real.mul_rpow (mul_nonneg (div_nonneg (Real.rpow_nonneg hc.le _) hκ.le)
      (Real.rpow_nonneg hX.le _)) (Real.rpow_nonneg hy.le _),
    Real.mul_rpow (div_nonneg (Real.rpow_nonneg hc.le _) hκ.le) (Real.rpow_nonneg hX.le _),
    ← Real.rpow_mul hX.le, ← Real.rpow_mul hy.le]
  congr 2
  ring

/-- Graph node L94-K (§4): continuous moving lower endpoints bounded away
from zero give continuous inner power integrals for every real exponent. -/
theorem l94K_innerContinuous {e δ X Y Z : ℝ} {lo : ℝ → ℝ}
    (hδ : 0 < δ) (hδX : δ ≤ X) (hlo : ContinuousOn lo (Icc Y Z))
    (hmap : ∀ y ∈ Icc Y Z, lo y ∈ Icc δ X) :
    ContinuousOn (fun y => ∫ x in lo y..X, x ^ e) (Icc Y Z) := by
  have hc : ContinuousOn (fun x : ℝ => x ^ e) (Icc δ X) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (hδ.trans_le hx.1)))
  have hi : IntegrableOn (fun x : ℝ => x ^ e) (uIcc δ X) volume := by
    simpa only [uIcc_of_le hδX] using hc.integrableOn_Icc
  have hF := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hδX] at hF
  exact hF.comp hlo hmap

end CriticalCollapse.RiiX2
