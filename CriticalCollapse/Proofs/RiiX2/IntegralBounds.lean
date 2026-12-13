module

public import CriticalCollapse.Proofs.RiiX2.PowerTriangle

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set MeasureTheory

/-- Graph node L94-K (§4 L.117–120): a shifted power estimate integrates
uniformly in the cutoff and in the moving curve. Constants are fixed before
X,Y,Z or the curve are quantified. This also proves integrability. -/
theorem l94K_outerWeighted {β b e ρ κ C0 c0 : ℝ}
    (hβ : 0 < β) (hρ : 0 < ρ) (hκ : 0 < κ) (hC : 0 < C0) (hc : 0 < c0)
    (hp : 0 ≤ e + 1 + κ) (hd : -1 < b - κ * ρ / β) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z : ℝ, ∀ lo : ℝ → ℝ,
      0 < X → 0 < Y → Y ≤ Z → Z ≤ C0 * X ^ β →
      ContinuousOn lo (Icc Y Z) →
      (∀ y ∈ Icc Y Z, c0 * y ^ (1 / β) ≤ lo y ∧ lo y ≤ X) →
      IntervalIntegrable (fun y => y ^ b * (∫ x in lo y..X, x ^ e) ^ ρ) volume Y Z ∧
      (∫ y in Y..Z, y ^ b * (∫ x in lo y..X, x ^ e) ^ ρ) ≤
        C * X ^ ((e + 1) * ρ + β * (b + 1)) := by
  let d := b - κ * ρ / β
  let D := (c0 ^ (-κ) / κ) ^ ρ
  let P := (e + 1 + κ) * ρ
  have hd1 : 0 < d + 1 := by dsimp [d]; linarith
  have hD : 0 < D := Real.rpow_pos_of_pos
    (div_pos (Real.rpow_pos_of_pos hc _) hκ) _
  refine ⟨D * C0 ^ (d + 1) / (d + 1),
    div_pos (mul_pos hD (Real.rpow_pos_of_pos hC _)) hd1, ?_⟩
  intro X Y Z lo hX hY hYZ hZ hlo hgeom
  let δ := c0 * Y ^ (1 / β)
  have hδ : 0 < δ := mul_pos hc (Real.rpow_pos_of_pos hY _)
  have hδX : δ ≤ X := (hgeom Y ⟨le_rfl, hYZ⟩).1.trans (hgeom Y ⟨le_rfl, hYZ⟩).2
  have hmap : ∀ y ∈ Icc Y Z, lo y ∈ Icc δ X := by
    intro y hy
    refine ⟨?_, (hgeom y hy).2⟩
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hY.le hy.1 (one_div_nonneg.mpr hβ.le)) hc.le).trans (hgeom y hy).1
  have hinner := l94K_innerContinuous (e := e) hδ hδX hlo hmap
  have hpowY : ContinuousOn (fun y : ℝ => y ^ b) (Icc Y Z) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (ne_of_gt (hY.trans_le hy.1)))
  have hF : ContinuousOn
      (fun y => y ^ b * (∫ x in lo y..X, x ^ e) ^ ρ) (Icc Y Z) :=
    hpowY.mul (hinner.rpow_const (fun _ _ => Or.inr hρ.le))
  have hFi : IntervalIntegrable
      (fun y => y ^ b * (∫ x in lo y..X, x ^ e) ^ ρ) volume Y Z :=
    hF.intervalIntegrable_of_Icc hYZ
  have hgi : IntervalIntegrable (fun y : ℝ => y ^ d) volume Y Z :=
    intervalIntegral.intervalIntegrable_rpow' (by simpa [d] using hd)
  refine ⟨hFi, ?_⟩
  have hpoint : ∀ y ∈ Icc Y Z,
      y ^ b * (∫ x in lo y..X, x ^ e) ^ ρ ≤ D * X ^ P * y ^ d := by
    intro y hy
    have hyp : 0 < y := hY.trans_le hy.1
    calc
      _ ≤ y ^ b * (D * X ^ P * y ^ (-κ * ρ / β)) :=
        mul_le_mul_of_nonneg_left
          (l94K_innerCurvePower hκ hp hc hyp (hgeom y hy).1 (hgeom y hy).2 hρ.le)
          (Real.rpow_nonneg hyp.le _)
      _ = _ := by
        rw [show d = b + (-κ * ρ / β) by dsimp [d]; ring,
          Real.rpow_add hyp]
        ring
  have hmon := intervalIntegral.integral_mono_on hYZ hFi (hgi.const_mul (D * X ^ P)) hpoint
  rw [intervalIntegral.integral_const_mul] at hmon
  have hprimitive : (∫ y in Y..Z, y ^ d) ≤ Z ^ (d + 1) / (d + 1) := by
    rw [integral_rpow (Or.inl (by simpa [d] using hd))]
    apply div_le_div_of_nonneg_right _ hd1.le
    exact sub_le_self _ (Real.rpow_nonneg hY.le _)
  have hupper : Z ^ (d + 1) ≤ (C0 * X ^ β) ^ (d + 1) :=
    Real.rpow_le_rpow (hY.le.trans hYZ) hZ hd1.le
  calc
    _ ≤ D * X ^ P * (Z ^ (d + 1) / (d + 1)) := hmon.trans
      (mul_le_mul_of_nonneg_left hprimitive (mul_nonneg hD.le (Real.rpow_nonneg hX.le _)))
    _ ≤ D * X ^ P * ((C0 * X ^ β) ^ (d + 1) / (d + 1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hupper hd1.le)
        (mul_nonneg hD.le (Real.rpow_nonneg hX.le _))
    _ = (D * C0 ^ (d + 1) / (d + 1)) * X ^ ((e + 1) * ρ + β * (b + 1)) := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le]
      have hexp : P + β * (d + 1) = (e + 1) * ρ + β * (b + 1) := by
        dsimp [P, d]
        field_simp
        ring
      rw [← hexp, Real.rpow_add hX]
      ring

/-- Graph node L94-K (§4): the positive output exponent alone supplies
an admissible weight; no restriction on the real inner exponent is needed. -/
theorem l94K_outerBound {β b e ρ C0 c0 : ℝ}
    (hβ : 0 < β) (hb : -1 < b) (hρ : 0 < ρ) (hC : 0 < C0) (hc : 0 < c0)
    (hE : 0 < (e + 1) * ρ + β * (b + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y Z : ℝ, ∀ lo : ℝ → ℝ,
      0 < X → 0 < Y → Y ≤ Z → Z ≤ C0 * X ^ β →
      ContinuousOn lo (Icc Y Z) →
      (∀ y ∈ Icc Y Z, c0 * y ^ (1 / β) ≤ lo y ∧ lo y ≤ X) →
      IntervalIntegrable (fun y => y ^ b * (∫ x in lo y..X, x ^ e) ^ ρ) volume Y Z ∧
      (∫ y in Y..Z, y ^ b * (∫ x in lo y..X, x ^ e) ^ ρ) ≤
        C * X ^ ((e + 1) * ρ + β * (b + 1)) := by
  have hB : 0 < β * (b + 1) := mul_pos hβ (by linarith)
  have htop : max 0 (-(e + 1)) < β * (b + 1) / ρ := by
    apply max_lt (div_pos hB hρ)
    apply (lt_div_iff₀ hρ).2
    nlinarith
  obtain ⟨κ, hlo, hhi⟩ := exists_between htop
  have hκ : 0 < κ := (le_max_left 0 (-(e + 1))).trans_lt hlo
  have hp : 0 < e + 1 + κ := by
    have := le_max_right 0 (-(e + 1))
    linarith
  have hκρ : κ * ρ < β * (b + 1) := (lt_div_iff₀ hρ).1 hhi
  have hd : -1 < b - κ * ρ / β := by
    have : κ * ρ / β < b + 1 := (div_lt_iff₀ hβ).2 (by nlinarith [hκρ])
    linarith
  exact l94K_outerWeighted hβ hρ hκ hC hc hp.le hd

end CriticalCollapse.RiiX2
