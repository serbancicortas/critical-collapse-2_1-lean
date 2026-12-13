module

public import CriticalCollapse.Proofs.NonColl.RealEnergyModelRows
public import CriticalCollapse.Proofs.NonColl.RealEnergyQuadraticRows
public import CriticalCollapse.Proofs.NonColl.RealErrorAlgebra

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory Rii283 Rii283.Bulk RiiX2

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4; source L.1638–1675):
the five weighted error contributions to the incoming energy on the real triangle.
This analytic component asserts no continuation premise. -/
theorem l94Audit_realEnergyErrorDu {c Λ L : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0) (hL : 0 < L) :
    let m := 1 / (2 * (1 - c ^ 2))
    ∃ C > 0, ∀ uIn u v δ₁ δ₂ : ℝ, (u,v) ∈ regionII c Λ uIn → |u| ≤ 1 →
      ∀ F a b theta eta eU eV : ℝ × ℝ → ℝ,
      let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
      let V := l94VChart m v
      let hi : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
      let D := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
      let B := fun G : ℝ × ℝ → ℝ => ∫ t in u..hi V, ∫ W in lo t..V, G (t,W)
      let Err := fun q => -F q - (2 * m)⁻¹ * a q * (eV q + theta q) - b q * (eU q + eta q)
      ContinuousOn F D → ContinuousOn a D → ContinuousOn b D →
      ContinuousOn theta D → ContinuousOn eta D → ContinuousOn eU D → ContinuousOn eV D →
      (∀ q ∈ D,
        |F q| ≤ L * (|q.1| ^ (1 / 2 - alphaC c) * |q.2| ^ (m - 1) + |q.1| ^ (c ^ 2)) ∧
        |a q| ≤ L * |q.1| ^ (c ^ 2) ∧
        |b q| ≤ L * |q.1| ^ (1 - alphaC c) * (|q.2| ^ (2 * m - 1) + |q.1| ^ (c ^ 2 + 2)) ∧
        |theta q| ≤ L * |q.1| ^ (-(1 / 2) : ℝ) * |q.2| ^ (m - 1) ∧
        |eta q| ≤ L * |q.1| ^ (-1 : ℝ)) →
      B (fun q => |q.1|⁻¹ * eV q ^ 2) ≤ |u| ^ δ₁ →
      (∀ W ∈ Icc (lo u) V, (∫ t in u..hi W, |t| ^ (c ^ 2) * eU (t,W) ^ 2) ≤ |u| ^ δ₂) →
      B (fun q => |q.1| ^ (c ^ 2) * |Err q * eU q|) ≤
        C * (|u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) +
          |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) +
          |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) +
          |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) +
          |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)) := by
  intro m
  have hm : 2 ≤ m := (l94Audit_sourceParameters hc hc1).1
  obtain ⟨CM,hCM,HM⟩ := l94Audit_realEnergyModelRows hc hc1 hΛ
  obtain ⟨CQ,hCQ,HQ⟩ := l94Audit_realEnergyQuadraticRows hc hc1 hΛ
  let B1 : ℝ := L * CM
  have hB1 : 0 < B1 := by dsimp [B1]; positivity
  let B2 : ℝ := L * CQ
  have hB2 : 0 < B2 := by dsimp [B2]; positivity
  let B3 : ℝ := L ^ 2 * CM
  have hB3 : 0 < B3 := by dsimp [B3]; positivity
  let B4 : ℝ := L * CQ
  have hB4 : 0 < B4 := by dsimp [B4]; positivity
  let B5 : ℝ := L ^ 2 * CM
  have hB5 : 0 < B5 := by dsimp [B5]; positivity
  let C := B1 + B2 + B3 + B4 + B5
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro uIn u v δ₁ δ₂ hp hu1 F a b theta eta eU eV lo V hi D B Err hF ha hb htheta heta heU heV hdata hA1 hA2
  obtain ⟨M3,M5,M7,M9,M10,M13⟩ := HM uIn u v δ₁ δ₂ hp hu1 eU eV heU heV hA1 hA2
  obtain ⟨Q1,Q2,Q4,Q6,Q11,Q12⟩ := HQ uIn u v δ₁ δ₂ hp hu1 eU eV heU heV hA1 hA2
  have hneg0 := (l94Audit_realTriangle hc hc1 hΛ hp).2.2.1
  have hneg : ∀ q ∈ D, q.1 < 0 := fun q hq => (hneg0 q hq).1
  have hnegV : ∀ q ∈ D, q.2 < 0 := fun q hq => (hneg0 q hq).2
  let f1 : ℝ × ℝ → ℝ := fun q => (|q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) * |q.2| ^ (m - 1) + |q.1| ^ (2 * c ^ 2)) * |eU q|
  let f2 : ℝ × ℝ → ℝ := fun q => |q.1| ^ (2 * c ^ 2) * |eU q * eV q|
  let f3 : ℝ × ℝ → ℝ := fun q => |q.1| ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ (m - 1) * |eU q|
  let f4 : ℝ × ℝ → ℝ := fun q => (|q.1| ^ (c ^ 2 + 1 - alphaC c) * |q.2| ^ (2 * m - 1) + |q.1| ^ (2 * c ^ 2 + 3 - alphaC c)) * eU q ^ 2
  let f5 : ℝ × ℝ → ℝ := fun q => (|q.1| ^ (c ^ 2 - alphaC c) * |q.2| ^ (2 * m - 1) + |q.1| ^ (2 * c ^ 2 + 2 - alphaC c)) * |eU q|
  have hf1 : ContinuousOn f1 D :=
    (((power_fst_continuous hneg (c ^ 2 + 1 / 2 - alphaC c)).mul (power_snd_continuous hnegV (m - 1))).add
      (power_fst_continuous hneg (2 * c ^ 2))).mul heU.abs
  have hf2 : ContinuousOn f2 D := (power_fst_continuous hneg (2 * c ^ 2)).mul (heU.mul heV).abs
  have hf3 : ContinuousOn f3 D := ((power_fst_continuous hneg (2 * c ^ 2 - 1 / 2)).mul
    (power_snd_continuous hnegV (m - 1))).mul heU.abs
  have hf4 : ContinuousOn f4 D :=
    (((power_fst_continuous hneg (c ^ 2 + 1 - alphaC c)).mul (power_snd_continuous hnegV (2 * m - 1))).add
      (power_fst_continuous hneg (2 * c ^ 2 + 3 - alphaC c))).mul (heU.pow 2)
  have hf5 : ContinuousOn f5 D :=
    (((power_fst_continuous hneg (c ^ 2 - alphaC c)).mul (power_snd_continuous hnegV (2 * m - 1))).add
      (power_fst_continuous hneg (2 * c ^ 2 + 2 - alphaC c))).mul heU.abs
  let fs : List (ℝ × ℝ → ℝ) :=
    [fun q => L * f1 q, fun q => L * f2 q, fun q => L ^ 2 * f3 q,
      fun q => L * f4 q, fun q => L ^ 2 * f5 q]
  have hfs : ∀ f ∈ fs, ContinuousOn f D := by
    intro f hf
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact continuousOn_const.mul hf1
    · exact continuousOn_const.mul hf2
    · exact continuousOn_const.mul hf3
    · exact continuousOn_const.mul hf4
    · exact continuousOn_const.mul hf5
  have hpoint (q : ℝ × ℝ) (hq : q ∈ D) :
      |q.1| ^ (c ^ 2) * |Err q * eU q| ≤
      (fs.map (fun f => f q)).sum := by
    obtain ⟨hFq, haq, hbq, hθq, hηq⟩ := hdata q hq
    have hx : 0 < |q.1| := abs_pos.mpr (hneg q hq).ne
    have hy : 0 < |q.2| := abs_pos.mpr (hnegV q hq).ne
    have H := l94Audit_realChartErrorPointwise (eU := eU q) (eV := eV q) hm hx hy hL.le hFq haq hbq hθq hηq
    have H' := mul_le_mul_of_nonneg_right H
      (mul_nonneg (Real.rpow_nonneg hx.le (c ^ 2)) (abs_nonneg (eU q)))
    have hp1 : |q.1| ^ (c ^ 2 + 1 / 2 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (1 / 2 - alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp2 : |q.1| ^ (2 * c ^ 2) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp3 : |q.1| ^ (2 * c ^ 2 - 1 / 2) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2 - 1 / 2) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp4 : |q.1| ^ (c ^ 2 + 1 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (1 - alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp5 : |q.1| ^ (2 * c ^ 2 + 3 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2 + 3 - alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hp6 : |q.1| ^ (c ^ 2 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (-alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
    have hp7 : |q.1| ^ (2 * c ^ 2 + 2 - alphaC c) = |q.1| ^ (c ^ 2) * |q.1| ^ (c ^ 2 + 2 - alphaC c) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hw : |q.1| ^ (1 - alphaC c) *
        (|q.2| ^ (2 * m - 1) + |q.1| ^ (c ^ 2 + 2)) =
        |q.1| ^ (1 - alphaC c) * |q.2| ^ (2 * m - 1) +
          |q.1| ^ (c ^ 2 + 3 - alphaC c) := by
      rw [mul_add, ← Real.rpow_add hx]
      congr 2
      ring
    convert H' using 1
    · dsimp only [Err]
      rw [abs_mul]
      ring
    · dsimp [fs, f1, f2, f3, f4, f5]
      simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero, abs_mul]
      rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hw, ← sq_abs (eU q)]
      ring
  have hErr : ContinuousOn Err D :=
    (hF.neg.sub ((continuousOn_const.mul ha).mul (heV.add htheta))).sub (hb.mul (heU.add heta))
  have hmono := l94Audit_realBulkMono hc hc1 hΛ hp
    ((power_fst_continuous hneg (c ^ 2)).mul (hErr.mul heU).abs) (continuousOn_list_sum fs hfs) hpoint
  change B (fun q => |q.1| ^ (c ^ 2) * |Err q * eU q|) ≤ B (fun q => (fs.map (fun f => f q)).sum) at hmono
  have hsum : B (fun q => (fs.map (fun f => f q)).sum) = (fs.map B).sum :=
    l94Audit_realBulkListSum hc hc1 hΛ hp fs hfs
  rw [hsum] at hmono
  have scale (f : ℝ × ℝ → ℝ) (a : ℝ) : B (fun q => a * f q) = a * B f := by
    dsimp only [B]
    simp_rw [intervalIntegral.integral_const_mul]
  simp only [fs,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,scale] at hmono
  have HI1 : B f1 ≤ CM * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) := M9
  have hc1 : B1 ≤ C := by dsimp [C]; linarith
  have HB1 : L * B f1 ≤ C * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) := by
    calc
      _ ≤ L * (CM * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c)) :=
        mul_le_mul_of_nonneg_left HI1 (by positivity)
      _ = B1 * |u| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) := by dsimp [B1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg (abs_nonneg u) _)
  have HI2 : B f2 ≤ CQ * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) := Q11
  have hc2 : B2 ≤ C := by dsimp [C]; linarith
  have HB2 : L * B f2 ≤ C * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) := by
    calc
      _ ≤ L * (CQ * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2)) :=
        mul_le_mul_of_nonneg_left HI2 (by positivity)
      _ = B2 * |u| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) := by dsimp [B2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg (abs_nonneg u) _)
  have HI3 : B f3 ≤ CM * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) := M10
  have hc3 : B3 ≤ C := by dsimp [C]; linarith
  have HB3 : L ^ 2 * B f3 ≤ C * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) := by
    calc
      _ ≤ L ^ 2 * (CM * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left HI3 (by positivity)
      _ = B3 * |u| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) := by dsimp [B3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg (abs_nonneg u) _)
  have HI4 : B f4 ≤ CQ * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) := Q12
  have hc4 : B4 ≤ C := by dsimp [C]; linarith
  have HB4 : L * B f4 ≤ C * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) := by
    calc
      _ ≤ L * (CQ * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2)) :=
        mul_le_mul_of_nonneg_left HI4 (by positivity)
      _ = B4 * |u| ^ (δ₂ + 3 - alphaC c + c ^ 2) := by dsimp [B4]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc4 (Real.rpow_nonneg (abs_nonneg u) _)
  have HI5 : B f5 ≤ CM * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := M13
  have hc5 : B5 ≤ C := by dsimp [C]; linarith
  have HB5 : L ^ 2 * B f5 ≤ C * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := by
    calc
      _ ≤ L ^ 2 * (CM * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2)) :=
        mul_le_mul_of_nonneg_left HI5 (by positivity)
      _ = B5 * |u| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := by dsimp [B5]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc5 (Real.rpow_nonneg (abs_nonneg u) _)
  have H := hmono.trans (add_le_add HB1 (add_le_add HB2 (add_le_add HB3 (add_le_add HB4 HB5))))
  convert H using 1
  ring

end CriticalCollapse.NonColl
