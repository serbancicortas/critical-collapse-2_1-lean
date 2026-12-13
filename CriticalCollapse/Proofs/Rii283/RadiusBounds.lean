module

public import CriticalCollapse.Proofs.Rii283.SourceSlices
public import CriticalCollapse.Proofs.Rii283.RadiusSlice
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.Rii283

open Set MeasureTheory

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1608): the source radius remainder from the already established outgoing
radius derivative comparison, without any additional field estimate as a hypothesis. -/
theorem preliminaryBoundsII_radius_of_outgoing_bound {c Λ uIn u v A H : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (_hcorner : (u, v) ∈ regionII c Λ uIn) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (D : Set (ℝ × ℝ)) (hsub : regionIIUVRect c Λ uIn u v ⊆ D)
    (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hdata : HasCurveCData c Λ uIn D A Ω2 r φ)
    (hbound : ∀ p ∈ regionIIUVRect c Λ uIn u v,
      |partialV D r p| ≤
        H * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)))
    {p : ℝ × ℝ} (hp : p ∈ regionIIUVRect c Λ uIn u v) (hX1 : |p.1| ≤ 1) :
    |r p + p.1 / 2| ≤
      (A + Riid288.curveK c Λ / 2 + H * (Riid288.curveK c Λ +
        (Riid288.curveK c Λ) ^ (1 - c ^ 2) / (1 - c ^ 2))) * |p.1| ^ (c ^ 2 + 2) := by
  let a := vCurve c Λ p.1
  let b := p.2
  have hab : a ≤ b := hp.2.2.2.1
  have hb : b < 0 := hp.1.2.2.2
  have hu : p.1 < 0 := hp.1.2.1
  have hX : 0 < |p.1| := abs_pos.mpr hu.ne
  have hK := Riid288.curveK_pos c hΛ
  have ha : |a| = Riid288.curveK c Λ * |p.1| ^ (c ^ 2 + 2) := by
    dsimp [a]
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc), abs_neg,
      abs_of_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (abs_nonneg p.1) _))]
  have ha0 : a < 0 := by
    dsimp [a]
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc)]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hX _))
  have hmap : MapsTo (fun t => (p.1, t)) (Icc a b) D :=
    fun t ht => hsub (vertical_mem_regionIIUVRect hp ht)
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1
  have hr1 : ContDiffOn ℝ 1 r D := hr3.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 (partialV D r) D := DoubleNull.contDiffOn_partialV hr3 hsol.2.1
  have hpair : ContinuousOn (fun t : ℝ => (p.1, t)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hi := radius_slice_integral_bound hc1 hab hb hX.le hH
    (hr1.continuousOn.comp hpair hmap)
    (hv2.continuousOn.comp hpair hmap)
    (fun t ht => vertical_slice_hasDerivWithinAt
      (hr1.differentiableOn one_ne_zero) hmap ht)
    (fun t ht => hbound _ (vertical_mem_regionIIUVRect hp ht))
  have hpC : (p.1, a) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1.1, hu⟩, rfl⟩
  have hC := (hdata _ hpC).2.2.2.2.1
  have hC' : |r (p.1, a) - (a + |p.1|) / 2| ≤ A * |p.1| ^ 3 := by
    simpa only [abs_of_neg hu, sub_eq_add_neg] using hC
  have hh := radius_remainder_from_slice_bound (sq_nonneg c) hc1 hK hA hH hX hX1 hb ha ha0 hC' hi
  simpa only [Function.comp_def, b, Prod.eta, abs_of_neg hu, neg_div, sub_neg_eq_add] using hh

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1612–1615): the incoming radius derivative has its stated quadratic remainder,
using the exact wave equation and the preceding radius and lapse comparisons. -/
theorem preliminaryBoundsII_du_radius_of_bounds {c Λ uIn u v A G Cr : ℝ}
    (hΛ : Λ < 0) (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hcorner : (u, v) ∈ regionII c Λ uIn)
    (_hA : 0 ≤ A) (hG : 0 ≤ G) (hCr : 0 ≤ Cr) (D : Set (ℝ × ℝ)) (hsub : regionIIUVRect c Λ uIn u v ⊆ D)
    (Ω2 r φ : ℝ × ℝ → ℝ)
    (hsol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hdata : HasCurveCData c Λ uIn D A Ω2 r φ)
    (hΩ : ∀ p ∈ regionIIUVRect c Λ uIn u v,
      Ω2 p ≤ G * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2))
    (hr : ∀ p ∈ regionIIUVRect c Λ uIn u v,
      |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2))
    {p : ℝ × ℝ} (hp : p ∈ regionIIUVRect c Λ uIn u v) (hX1 : |p.1| ≤ 1) :
    (|∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t)| ≤
      (G * (1 / 2 + Cr) * (Riid288.curveK c Λ) ^ (1 - c ^ 2) / (1 - c ^ 2)) * |p.1| ^ (2 : ℕ)) ∧
    |partialU D r p + 1 / 2| ≤
      (A + |Λ| / 2 * (G * (1 / 2 + Cr) *
        (Riid288.curveK c Λ) ^ (1 - c ^ 2) / (1 - c ^ 2))) * |p.1| ^ (2 : ℕ) := by
  let a := vCurve c Λ p.1
  let b := p.2
  have hab : a ≤ b := hp.2.2.2.1
  have hb : b < 0 := hp.1.2.2.2
  have hu : p.1 < 0 := hp.1.2.1
  have hX : 0 < |p.1| := abs_pos.mpr hu.ne
  have hK := Riid288.curveK_pos c hΛ
  have ha : |a| = Riid288.curveK c Λ * |p.1| ^ (c ^ 2 + 2) := by
    dsimp [a]
    rw [Riid288.vCurve_eq (sq_pos_of_ne_zero hc), abs_neg,
      abs_of_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (abs_nonneg p.1) _))]
  have hmap : MapsTo (fun t => (p.1, t)) (Icc a b) D :=
    fun t ht => hsub (vertical_mem_regionIIUVRect hp ht)
  have hpair : ContinuousOn (fun t : ℝ => (p.1, t)) (Icc a b) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hrsmall : ∀ t ∈ Icc a b, |r (p.1, t)| ≤ (1 / 2 + Cr) * |p.1| := by
    intro t ht
    have hh := hr _ (vertical_mem_regionIIUVRect hp ht)
    have hpw : |p.1| ^ (c ^ 2 + 2) ≤ |p.1| := by
      calc
        _ ≤ |p.1| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hX hX1 (by nlinarith [sq_nonneg c])
        _ = _ := Real.rpow_one _
    have he : |r (p.1, t)| ≤ |r (p.1, t) + p.1 / 2| + |p.1 / 2| := by
      calc
        _ = |(r (p.1, t) + p.1 / 2) - p.1 / 2| := by congr 1; ring
        _ ≤ _ := by simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (r (p.1, t) + p.1 / 2) 0 (p.1 / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
    nlinarith only [he, hh, mul_le_mul_of_nonneg_left hpw hCr]
  have hΩabs : ∀ t ∈ Icc a b, |Ω2 (p.1, t)| ≤ G * |p.1| ^ (c ^ 2) * |t| ^ (-c ^ 2) := by
    intro t ht
    rw [abs_of_pos (hsol.2.2.2.2.2.1 _ (hmap ht))]
    exact hΩ _ (vertical_mem_regionIIUVRect hp ht)
  have hInt := lapse_radius_slice_integral_bound (sq_nonneg c) hc1 hK hG
    (show 0 ≤ 1 / 2 + Cr by linarith) hX hX1 hab hb ha
    (hsol.2.2.1.continuousOn.comp hpair hmap)
    (hsol.2.2.2.1.continuousOn.comp hpair hmap) hΩabs hrsmall
  simp only [Function.comp_def, a, b] at hInt
  refine ⟨hInt, ?_⟩
  have hId := (preliminaryBoundsII_slice_identities hc hΛ hcorner D hsub Ω2 r φ hsol hp).2
  have hpC : (p.1, a) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1.1, hu⟩, rfl⟩
  have hC := (hdata _ hpC).2.2.2.2.2.1
  have hdiff : |partialU D r p - partialU D r (p.1, a)| ≤
      |Λ| / 2 * (G * (1 / 2 + Cr) * (Riid288.curveK c Λ) ^ (1 - c ^ 2) / (1 - c ^ 2)) * |p.1| ^ 2 := by
    rw [hId, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hh := mul_le_mul_of_nonneg_left hInt (show 0 ≤ |Λ| / 2 by positivity)
    simpa only [mul_assoc] using hh
  have htri := abs_add_le (partialU D r p - partialU D r (p.1, a))
    (partialU D r (p.1, a) + 1 / 2)
  have he : (partialU D r p - partialU D r (p.1, a)) +
      (partialU D r (p.1, a) + 1 / 2) = partialU D r p + 1 / 2 := by ring
  rw [he] at htri
  nlinarith only [htri, hdiff, hC]

end CriticalCollapse.Rii283
