module

public import CriticalCollapse.Proofs.Rii283.BulkCalculus

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
evaluation bound for every model monomial on the actual curvilinear source region.
Here K is the coefficient in the source formula V_C(t)=-K|t|^(2-alpha). -/
lemma model_integral_bound {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V K a b : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V) (hK : 0 < K)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c)))
    (hb : -1 < b) (he : -1 < a + (2 - alphaC c) * (b + 1)) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), ∫ W in coordV n (vCurve c Λ t)..V,
      |t| ^ a * |W| ^ b) ≤
    (K ^ (b + 1) / ((b + 1) * (a + (2 - alphaC c) * (b + 1) + 1))) *
      |u| ^ (a + (2 - alphaC c) * (b + 1) + 1) := by
  let β := 2 - alphaC c
  let e := a + β * (b + 1)
  let M := K ^ (b + 1) / (b + 1)
  let z := uCurve c Λ (-|V| ^ (2 * n))
  have hub : u < z := Eii303.regionIIRect_endpoints_lt hn hc hΛ hp hnd
  have hz : z < 0 := by
    have hV := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.2.2
    exact SmallB151.uCurve_neg hΛ.ne (neg_neg_of_pos (pow_pos (abs_pos.mpr hV.ne) _)).ne
  have hneg (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn u V) : q.1 < 0 ∧ q.2 < 0 := by
    have h := (SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1
    exact ⟨h.2.1, h.2.2.2⟩
  have hmodel : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ a * |q.2| ^ b)
      (regionIIRect n c Λ uIn u V) :=
    (power_fst_continuous (fun q hq => (hneg q hq).1) a).mul
      (power_snd_continuous (fun q hq => (hneg q hq).2) b)
  have houter := (Eii303.regionIIRect_fubini_swap hn hc hΛ hp hnd hmodel).2.1
  have hweight : ContinuousOn (fun t : ℝ => M * |t| ^ e) (Icc u z) :=
    continuousOn_const.mul (continuous_abs.continuousOn.rpow_const fun t ht =>
      Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hz).ne))
  have hpoint (t : ℝ) (ht : t ∈ Icc u z) :
      (∫ W in coordV n (vCurve c Λ t)..V, |t| ^ a * |W| ^ b) ≤ M * |t| ^ e := by
    have ht0 : t < 0 := ht.2.trans_lt hz
    have hV0 : V < 0 := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.2.2
    have hle := (Eii303.regionIIRect_VC_bounds hn hc hΛ hp ht).2
    rw [intervalIntegral.integral_const_mul]
    have hpow := negative_power_integral_le (q := -b) (by linarith) hle hV0
    simp only [neg_neg, sub_neg_eq_add] at hpow
    have hEq : |t| ^ a * (|coordV n (vCurve c Λ t)| ^ (1 + b) / (1 + b)) = M * |t| ^ e := by
      rw [hVC t, abs_neg, abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr ht0.ne) _)),
        Real.mul_rpow hK.le (Real.rpow_nonneg (abs_nonneg t) _),
        ← Real.rpow_mul (abs_nonneg t)]
      dsimp [M, e, β]
      rw [show 1 + b = b + 1 by ring]
      rw [Real.rpow_add (abs_pos.mpr ht0.ne)]
      ring
    exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (abs_nonneg t) a)).trans_eq hEq
  have hmono := intervalIntegral.integral_mono_on hub.le houter
    (hweight.intervalIntegrable_of_Icc hub.le) hpoint
  have hpower := negative_power_integral_le (q := -e) (by dsimp [e, β]; linarith) hub.le hz
  simp only [neg_neg, sub_neg_eq_add] at hpower
  have hM : 0 ≤ M := div_nonneg (Real.rpow_nonneg hK.le _) (by linarith)
  calc
    _ ≤ ∫ t in u..z, M * |t| ^ e := hmono
    _ = M * ∫ t in u..z, |t| ^ e := intervalIntegral.integral_const_mul _ _
    _ ≤ M * (|u| ^ (1 + e) / (1 + e)) := mul_le_mul_of_nonneg_left hpower hM
    _ = _ := by
      rw [show 1 + e = a + (2 - alphaC c) * (b + 1) + 1 by dsimp [e, β]; ring]
      dsimp [M]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end CriticalCollapse.Rii283.Bulk
