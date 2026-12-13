module

public import CriticalCollapse.Proofs.Rii283.BulkMixed

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
analytic assembly of all four source powers on the full weak-inequality source
carrier. The constant precedes the initial time, point, error exponents and
fields. The explicit pointwise majorant is the first line of L.1600–1602;
A1 and A2 retain their literal integral meanings. -/
theorem bulkPhiProduct_chart_of_bounds {n : ℕ} (hn : 4 ≤ n) {c Λ K M : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) (hK : 0 < K) (hM : 0 < M)
    (hVC : ∀ t : ℝ, coordV n (vCurve c Λ t) = -(K * |t| ^ (2 - alphaC c))) :
    ∃ C > 0, ∀ uIn u V δ₁ δ₂ : ℝ, (u, V) ∈ regionIIV n c Λ uIn →
      ∀ fU fV eU eV : ℝ × ℝ → ℝ,
      let D := regionIIRect n c Λ uIn u V
      ContinuousOn fU D → ContinuousOn fV D → ContinuousOn eU D → ContinuousOn eV D →
      (∀ q ∈ D, |fU q * fV q| ≤ M *
        (|q.1| ^ (-(3 / 2 : ℝ)) * |q.2| ^ ((n : ℝ) - 1) +
          |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ ((n : ℝ) - 1) * |eU q| +
          |q.1| ^ (-(1 : ℝ)) * |eV q| + |eU q * eV q|)) →
      ((∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
        ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * eV (t, W) ^ 2) ≤ |u| ^ δ₁) →
      (∀ W ∈ Icc (coordV n (vCurve c Λ u)) V,
        (∫ t in u..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * eU (t, W) ^ 2) ≤ |u| ^ δ₂) →
      (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
        ∫ W in coordV n (vCurve c Λ t)..V, |fU (t, W) * fV (t, W)|) ≤
        C * (|u| ^ (alphaC c / (2 * c ^ 2)) + |u| ^ (1 + δ₂ / 2) +
          |u| ^ ((δ₁ + 2 - alphaC c) / 2) +
          |u| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2)) := by
  let A := K ^ (n : ℝ) / ((n : ℝ) * ((c ^ 2 + 1) / 2))
  let B := (K + K ^ (2 * (n : ℝ) - 1) / ((2 * (n : ℝ) - 1) * alphaC c)) / 2
  let E := (1 + K / (2 - alphaC c)) / 2
  let F := (1 + K) / 2
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 := (Eiib299.csq_bounds_of_eq hn hc).2.2.1
  have hα : 0 < alphaC c := by unfold alphaC; positivity
  have hβ := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hA : 0 < A := div_pos (Real.rpow_pos_of_pos hK _) (mul_pos (by linarith) (by positivity))
  have hn2 : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  let C := M * (A + B + E + F)
  have hC : 0 < C := mul_pos hM (by positivity)
  refine ⟨C, hC, ?_⟩
  intro uIn u V δ₁ δ₂ hp fU fV eU eV D hfU hfV heU heV hpoint hA1 hA2
  have hp' := (SmallB151.regionIIV_iff (by omega) c Λ uIn (u, V)).1 hp
  rcases lt_or_eq_of_le hp'.2.2.1 with hnd | heq
  · have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
    have hneg := hgeom.2.2.1
    have hnegV (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
      ((SmallB151.regionIIV_iff (by omega) c Λ uIn q).1 hq.1).2.2.2
    let f₁ : ℝ × ℝ → ℝ := fun q => |q.1| ^ (-(3 / 2 : ℝ)) * |q.2| ^ ((n : ℝ) - 1)
    let f₂ : ℝ × ℝ → ℝ := fun q => |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ ((n : ℝ) - 1) * |eU q|
    let f₃ : ℝ × ℝ → ℝ := fun q => |q.1| ^ (-(1 : ℝ)) * |eV q|
    let f₄ : ℝ × ℝ → ℝ := fun q => |eU q * eV q|
    have hc₁ : ContinuousOn f₁ D := (power_fst_continuous hneg _).mul (power_snd_continuous hnegV _)
    have hc₂ : ContinuousOn f₂ D := ((power_fst_continuous hneg _).mul
      (power_snd_continuous hnegV _)).mul heU.abs
    have hc₃ : ContinuousOn f₃ D := (power_fst_continuous hneg _).mul heV.abs
    have hc₄ : ContinuousOn f₄ D := (heU.mul heV).abs
    have H := Eii303.regionIIRect_iterated_u_mono hn hc hΛ hp hnd
      (hfU.mul hfV).abs (continuousOn_const.mul (((hc₁.add hc₂).add hc₃).add hc₄)) hpoint
    dsimp only [Pi.mul_apply, Pi.add_apply] at H
    rw [iterated_const_mul n c Λ u V M (fun q => f₁ q + f₂ q + f₃ q + f₄ q),
      iterated_add hn hc hΛ hp hnd (f := fun q => f₁ q + f₂ q + f₃ q) (g := f₄)
        ((hc₁.add hc₂).add hc₃) hc₄,
      iterated_add hn hc hΛ hp hnd (f := fun q => f₁ q + f₂ q) (g := f₃) (hc₁.add hc₂) hc₃,
      iterated_add hn hc hΛ hp hnd (f := f₁) (g := f₂) hc₁ hc₂] at H
    have H₁ := model_approx_product hn hc hΛ hp hnd hK hVC
    have H₂ := outgoing_approx_incoming_error hn hc hΛ hp hnd hK hVC heU hA2
    have H₃ := incoming_approx_outgoing_error hn hc hΛ hp hnd hK hVC heV hA1
    have H₄ := error_product hn hc hΛ hp hnd hK hVC heU heV hA1 hA2
    have HS := add_le_add (add_le_add (add_le_add H₁ H₂) H₃) H₄
    have HM := mul_le_mul_of_nonneg_left HS hM.le
    have haP : 0 ≤ |u| ^ (alphaC c / (2 * c ^ 2)) := Real.rpow_nonneg (abs_nonneg u) _
    have hbP : 0 ≤ |u| ^ (1 + δ₂ / 2) := Real.rpow_nonneg (abs_nonneg u) _
    have heP : 0 ≤ |u| ^ ((δ₁ + 2 - alphaC c) / 2) := Real.rpow_nonneg (abs_nonneg u) _
    have hfP : 0 ≤ |u| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + 2 - alphaC c) / 2) := Real.rpow_nonneg (abs_nonneg u) _
    apply H.trans (HM.trans ?_)
    change M * (A * _ + B * _ + E * _ + F * _) ≤ M * (A + B + E + F) * _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM.le
    nlinarith [mul_nonneg hA.le hbP, mul_nonneg hA.le heP, mul_nonneg hA.le hfP,
      mul_nonneg hB.le haP, mul_nonneg hB.le heP, mul_nonneg hB.le hfP,
      mul_nonneg hE.le haP, mul_nonneg hE.le hbP, mul_nonneg hE.le hfP,
      mul_nonneg hF.le haP, mul_nonneg hF.le hbP, mul_nonneg hF.le heP]
  · have hback := SmallB151.VC_uC n (by omega) hq0.ne' hΛ.ne hp'.2.2.2.le
    have hz0 : uCurve c Λ (-|V| ^ (2 * n)) ≤ 0 := SmallB151.uCurve_nonpos _ _ _
    have hz : uCurve c Λ (-|V| ^ (2 * n)) = u :=
      (SmallB151.VC_strictMonoOn hn hc hΛ).injOn hz0 hp'.2.1.le (hback.trans heq.symm)
    rw [hz, intervalIntegral.integral_same]
    positivity

end CriticalCollapse.Rii283.Bulk
