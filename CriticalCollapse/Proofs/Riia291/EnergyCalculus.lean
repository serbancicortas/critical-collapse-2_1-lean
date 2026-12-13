module

public import CriticalCollapse.Proofs.Rii283.BulkEnergy
public import CriticalCollapse.Proofs.Rii283.BulkWeighted

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283 Rii283.Bulk

/-- The source double integral in (u,V), arXiv v1 L.1553–1560: integration over the
curvilinear triangle from u to u_C(V), then from V_C(t) to V. -/
noncomputable def regionIntegral (n : ℕ) (c Λ u V : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
    ∫ W in coordV n (vCurve c Λ t)..V, f (t, W)

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1691–1734): A2 controls every stronger incoming
u-weight, with its exact source power and a coefficient independent of δ. -/
lemma incoming_weighted_square {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ a : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eU : ℝ × ℝ → ℝ} (heU : ContinuousOn eU (regionIIRect n c Λ uIn u V))
    (hA2 : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ)
    (ha : c ^ 2 ≤ a) :
    regionIntegral n c Λ u V (fun q => |q.1| ^ a * eU q ^ 2) ≤
      K * |u| ^ (δ + a - c ^ 2 + 2 - alphaC c) := by
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  have hu0 : u < 0 := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1
  have hpoint (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) :
      |q.1| ^ a * eU q ^ 2 ≤ |u| ^ (a - c ^ 2) * (|q.1| ^ (c ^ 2) * eU q ^ 2) := by
    have hx : 0 < |q.1| := abs_pos.mpr (hneg q hq).ne
    have hle : |q.1| ≤ |u| := by
      rw [abs_of_neg (hneg q hq), abs_of_neg hu0]
      linarith only [hq.2.1]
    have hpow := Real.rpow_le_rpow hx.le hle (by linarith : 0 ≤ a - c ^ 2)
    calc
      |q.1| ^ a * eU q ^ 2 = |q.1| ^ (a - c ^ 2) * (|q.1| ^ (c ^ 2) * eU q ^ 2) := by
        rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow
        (mul_nonneg (Real.rpow_nonneg hx.le (c ^ 2)) (sq_nonneg (eU q)))
  have hmono := Eii303.regionIIRect_iterated_u_mono hn hc hΛ hp hnd
    ((power_fst_continuous hneg a).mul (heU.pow 2))
    (continuousOn_const.mul ((power_fst_continuous hneg (c ^ 2)).mul (heU.pow 2))) hpoint
  dsimp only [Pi.mul_apply, Pi.pow_apply] at hmono
  rw [iterated_const_mul n c Λ u V (|u| ^ (a - c ^ 2))
    (fun q => |q.1| ^ (c ^ 2) * eU q ^ 2)] at hmono
  have hE := incoming_bulk_energy hn hc hΛ hp hnd hK hVC heU hA2
  calc
    _ ≤ |u| ^ (a - c ^ 2) *
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
        ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ (c ^ 2) * eU (t, W) ^ 2) := hmono
    _ ≤ |u| ^ (a - c ^ 2) * (K * |u| ^ (δ + 2 - alphaC c)) :=
      mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg (abs_nonneg u) _)
    _ = _ := by
      rw [show |u| ^ (a - c ^ 2) * (K * |u| ^ (δ + 2 - alphaC c)) =
        K * (|u| ^ (a - c ^ 2) * |u| ^ (δ + 2 - alphaC c)) by ring,
        ← Real.rpow_add (abs_pos.mpr hu0.ne)]
      congr 2
      ring

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1691–1734): the source curve gives the exact
monomial comparison used to replace nonnegative powers of |V|. -/
lemma monomial_le_u_power {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K a b : ℝ}
    (_hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (_hΛ : Λ < 0)
    (_hp : (u, V) ∈ regionIIV n c Λ uIn)
    (_hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    (hb : 0 ≤ b) {q : ℝ × ℝ} (hq : q ∈ regionIIRect n c Λ uIn u V) :
    |q.1| ^ a * |q.2| ^ b ≤ K ^ b * |q.1| ^ (a + (2 - alphaC c) * b) := by
  have hq0 := (SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1
  have hx : 0 < |q.1| := abs_pos.mpr hq0.2.1.ne
  have hW : |q.2| ≤ K * |q.1| ^ (2 - alphaC c) := by
    rw [abs_of_neg hq0.2.2.2]
    have h := hq.2.2.2.1
    rw [hVC q.1] at h
    linarith
  have hbnd := Real.rpow_le_rpow (abs_nonneg q.2) hW hb
  have hmul := mul_le_mul_of_nonneg_left hbnd (Real.rpow_nonneg hx.le a)
  convert hmul using 1
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    Real.rpow_add hx]
  ring

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1691–1734): a mixed monomial weight in A2,
with the constant and final exponent stated directly. -/
lemma incoming_monomial_square {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K δ a b : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    {eU : ℝ × ℝ → ℝ} (heU : ContinuousOn eU (regionIIRect n c Λ uIn u V))
    (hA2 : ∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
      (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ)
    (hb : 0 ≤ b) (ha : c ^ 2 ≤ a + (2 - alphaC c) * b) :
    regionIntegral n c Λ u V (fun q => |q.1| ^ a * |q.2| ^ b * eU q ^ 2) ≤
      (K ^ b * K) * |u| ^ (δ + a + (2 - alphaC c) * b - c ^ 2 + 2 - alphaC c) := by
  have hneg := (SmallB151.regionIIRect_geometry hn hc hΛ hp hnd).2.2.1
  have hnegV (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
  have hmono := Eii303.regionIIRect_iterated_u_mono hn hc hΛ hp hnd
    (F := fun q => |q.1| ^ a * |q.2| ^ b * eU q ^ 2)
    (G := fun q => K ^ b * (|q.1| ^ (a + (2 - alphaC c) * b) * eU q ^ 2))
    (((power_fst_continuous hneg a).mul (power_snd_continuous hnegV b)).mul (heU.pow 2))
    (continuousOn_const.mul ((power_fst_continuous hneg (a + (2 - alphaC c) * b)).mul (heU.pow 2)))
    (fun q hq => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (monomial_le_u_power (a := a) hn hc hΛ hp hnd hK hVC hb hq) (sq_nonneg (eU q)))
  dsimp only [Pi.mul_apply, Pi.pow_apply] at hmono
  rw [iterated_const_mul n c Λ u V (K ^ b)
    (fun q => |q.1| ^ (a + (2 - alphaC c) * b) * eU q ^ 2)] at hmono
  have hE := incoming_weighted_square hn hc hΛ hp hnd hK hVC heU hA2 ha
  calc
    _ ≤ K ^ b * regionIntegral n c Λ u V
        (fun q => |q.1| ^ (a + (2 - alphaC c) * b) * eU q ^ 2) := hmono
    _ ≤ K ^ b * (K * |u| ^ (δ + (a + (2 - alphaC c) * b) - c ^ 2 + 2 - alphaC c)) :=
      mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hK.le _)
    _ = _ := by
      rw [show δ + (a + (2 - alphaC c) * b) - c ^ 2 + 2 - alphaC c =
        δ + a + (2 - alphaC c) * b - c ^ 2 + 2 - alphaC c by ring]
      ring

end CriticalCollapse.Riia291
