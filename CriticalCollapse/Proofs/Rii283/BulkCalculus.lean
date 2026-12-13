module

public import CriticalCollapse.Proofs.Eii303.Main
public import CriticalCollapse.Proofs.Rii283.SliceIntegrals

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
linearity of the source iterated integral. -/
lemma iterated_add {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (regionIIRect n c Λ uIn u V))
    (hg : ContinuousOn g (regionIIRect n c Λ uIn u V)) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), ∫ W in coordV n (vCurve c Λ t)..V,
      (f (t, W) + g (t, W))) =
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), ∫ W in coordV n (vCurve c Λ t)..V, f (t, W)) +
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), ∫ W in coordV n (vCurve c Λ t)..V, g (t, W)) := by
  have hub := Eii303.regionIIRect_endpoints_lt hn hc hΛ hp hnd
  have hfi := Eii303.regionIIRect_fubini_swap hn hc hΛ hp hnd hf
  have hgi := Eii303.regionIIRect_fubini_swap hn hc hΛ hp hnd hg
  rw [← intervalIntegral.integral_add hfi.2.1 hgi.2.1]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hub.le] at ht
  exact intervalIntegral.integral_add
    (Eii303.regionIIRect_indicator_V_integral hn hc hΛ hp hnd ht hf).1
    (Eii303.regionIIRect_indicator_V_integral hn hc hΛ hp hnd ht hg).1

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
constant factors in the source double integral. -/
lemma iterated_const_mul (n : ℕ) (c Λ u V a : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)), ∫ W in coordV n (vCurve c Λ t)..V,
      a * f (t, W)) =
    a * (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, f (t, W)) := by
  simp_rw [intervalIntegral.integral_const_mul]

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
Cauchy–Schwarz with a scale chosen to retain the exact source exponents.
The proof uses pointwise Young inequality, so it also covers zero energies. -/
lemma iterated_product_le {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V A B a b : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (regionIIRect n c Λ uIn u V))
    (hg : ContinuousOn g (regionIIRect n c Λ uIn u V))
    (hF : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, f (t, W) ^ 2) ≤ A * |u| ^ a)
    (hG : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, g (t, W) ^ 2) ≤ B * |u| ^ b) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |f (t, W) * g (t, W)|) ≤
      ((A + B) / 2) * |u| ^ ((a + b) / 2) := by
  have hu : u < 0 := ((SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp).2.1
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  let s := |u| ^ ((b - a) / 2)
  have hs : 0 < s := Real.rpow_pos_of_pos hx _
  have hpoint (q : ℝ × ℝ) :
      2 * |f q * g q| ≤ s * f q ^ 2 + s⁻¹ * g q ^ 2 := by
    have hh := sq_nonneg (s * |f q| - |g q|)
    simp only [sub_sq, mul_pow, sq_abs] at hh
    rw [abs_mul]
    field_simp [hs.ne']
    nlinarith only [hh]
  have hmono := Eii303.regionIIRect_iterated_u_mono hn hc hΛ hp hnd
    (continuousOn_const.mul (hf.mul hg).abs)
    ((continuousOn_const.mul (hf.pow 2)).add (continuousOn_const.mul (hg.pow 2)))
    (fun q _ => hpoint q)
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at hmono
  rw [iterated_add hn hc hΛ hp hnd
      (f := fun q => s * f q ^ 2) (g := fun q => s⁻¹ * g q ^ 2)
      (continuousOn_const.mul (hf.pow 2)) (continuousOn_const.mul (hg.pow 2)),
    iterated_const_mul n c Λ u V 2 (fun q => |f q * g q|),
    iterated_const_mul n c Λ u V s (fun q => f q ^ 2),
    iterated_const_mul n c Λ u V s⁻¹ (fun q => g q ^ 2)] at hmono
  have hbounds := add_le_add (mul_le_mul_of_nonneg_left hF hs.le)
    (mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hs.le))
  have heq : s * (A * |u| ^ a) + s⁻¹ * (B * |u| ^ b) =
      (A + B) * |u| ^ ((a + b) / 2) := by
    dsimp [s]
    rw [← Real.rpow_neg hx.le]
    calc
      _ = A * (|u| ^ ((b - a) / 2) * |u| ^ a) +
          B * (|u| ^ (-((b - a) / 2)) * |u| ^ b) := by ring
      _ = _ := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        ring_nf
  rw [heq] at hbounds
  linarith

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
continuity of real-power weights on the negative source chart. -/
lemma power_fst_continuous {D : Set (ℝ × ℝ)}
    (hneg : ∀ q ∈ D, q.1 < 0) (a : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ a) D :=
  (continuous_abs.comp continuous_fst).continuousOn.rpow_const fun q hq =>
    Or.inl (abs_ne_zero.mpr (hneg q hq).ne)

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
continuity of the outgoing real-power weight on the negative source chart. -/
lemma power_snd_continuous {D : Set (ℝ × ℝ)}
    (hneg : ∀ q ∈ D, q.2 < 0) (a : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => |q.2| ^ a) D :=
  (continuous_abs.comp continuous_snd).continuousOn.rpow_const fun q hq =>
    Or.inl (abs_ne_zero.mpr (hneg q hq).ne)

end CriticalCollapse.Rii283.Bulk
