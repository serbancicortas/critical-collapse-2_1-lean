module

public import CriticalCollapse.Proofs.Rii283.BulkModel

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
the source A2 horizontal energy, integrated using the landed Fubini theorem,
controls the weighted incoming bulk energy. No derivative bound is substituted
for the bootstrap integral hypothesis. -/
lemma incoming_bulk_energy {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (_hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eU : ℝ × ℝ → ℝ} (heU : ContinuousOn eU (regionIIRect n c Λ uIn u V))
    (hA2 : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤
      K * |u| ^ (δ + 2 - alphaC c) := by
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hcont := (power_fst_continuous hneg (c ^ 2)).mul (heU.pow 2)
  have hswap := Eii303.regionIIRect_fubini_swap hn hc hΛ hp hnd hcont
  dsimp only [Pi.mul_apply, Pi.pow_apply] at hswap
  rw [← hswap.2.2]
  have hi := intervalIntegral.integral_mono_on hnd.le hswap.1 intervalIntegrable_const hA2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hV0 : V < 0 := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.2.2
  have hu0 : u < 0 := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1
  calc
    _ ≤ (V - coordV n (vCurve c Λ u)) * |u| ^ δ := hi
    _ ≤ (K * |u| ^ (2 - alphaC c)) * |u| ^ δ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg u) _)
      rw [hVC u]
      linarith only [hV0]
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add (abs_pos.mpr hu0.ne)]
      congr 2
      ring

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
A2 also controls the incoming bulk energy with the weight |u'| required when
paired with A1's weight |u'|⁻¹. -/
lemma incoming_bulk_energy_weight_one {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eU : ℝ × ℝ → ℝ} (heU : ContinuousOn eU (regionIIRect n c Λ uIn u V))
    (hA2 : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |t| * eU (t, W) ^ 2) ≤
      K * |u| ^ (δ + 1 - c ^ 2 + 2 - alphaC c) := by
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  have hu0 : u < 0 := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1
  have hq1 := (Eiib299.csq_bounds_of_eq hn hc).2.1
  have hpoint (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) :
      |q.1| * eU q ^ 2 ≤ |u| ^ (1 - c ^ 2) * (|q.1| ^ (c ^ 2) * eU q ^ 2) := by
    have hx : 0 < |q.1| := abs_pos.mpr (hneg q hq).ne
    have hle : |q.1| ≤ |u| := by
      rw [abs_of_neg (hneg q hq), abs_of_neg hu0]
      linarith only [hq.2.1]
    have hpow := Real.rpow_le_rpow hx.le hle (by linarith : 0 ≤ 1 - c ^ 2)
    calc
      |q.1| * eU q ^ 2 = |q.1| ^ (1 - c ^ 2) * (|q.1| ^ (c ^ 2) * eU q ^ 2) := by
        rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (Real.rpow_nonneg hx.le (c ^ 2)) (sq_nonneg (eU q)))
  have hmono := Eii303.regionIIRect_iterated_u_mono hn hc hΛ hp hnd
    ((continuous_abs.comp continuous_fst).continuousOn.mul (heU.pow 2))
    (continuousOn_const.mul ((power_fst_continuous hneg (c ^ 2)).mul (heU.pow 2))) hpoint
  dsimp only [Pi.mul_apply, Pi.pow_apply] at hmono
  rw [iterated_const_mul n c Λ u V (|u| ^ (1 - c ^ 2))
    (fun q => |q.1| ^ (c ^ 2) * eU q ^ 2)] at hmono
  have hE := incoming_bulk_energy hn hc hΛ hp hnd hK hVC heU hA2
  calc
    _ ≤ |u| ^ (1 - c ^ 2) *
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
        ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ (c ^ 2) * eU (t, W) ^ 2) := hmono
    _ ≤ |u| ^ (1 - c ^ 2) * (K * |u| ^ (δ + 2 - alphaC c)) :=
      mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg (abs_nonneg u) _)
    _ = _ := by
      calc
        _ = K * (|u| ^ (1 - c ^ 2) * |u| ^ (δ + 2 - alphaC c)) := by ring
        _ = _ := by
          rw [← Real.rpow_add (abs_pos.mpr hu0.ne)]
          congr 2
          ring

end CriticalCollapse.Rii283.Bulk
