module

public import CriticalCollapse.Proofs.MiscBGB.PhysicalSource

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem

/-- BRANCH-ZERO L114-144: the coefficient of the selected complete source
is positive and is fixed before the initial cone or any evaluation point. -/
theorem bgSourceCoefficient_pos {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    0 < bgSourceCoefficient hn hΛ :=
  (Classical.choose_spec (Classical.choose_spec
    (B0ChainARecovery.b0Sol_glue_across_C_source n hn Λ hΛ)).2).1

/-- IIF-GAM source support (II-F-CLOSE section 5): on the Region II part
of the actual selected background, the full IN41 lower radial-Jacobian row
bounds W = gamma*r/r_V. Its coefficient is explicit and uniform before the
cone. The lower Jacobian is derived from the constructed source, not an
additional hypothesis on the numerical IIF-BG upper rows. -/
theorem bgSource_W_bound {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    (p : ℝ × ℝ) (hp : p ∈ B0.toUV n '' B0.regionII n Λ uIn) :
    let C := bgSourceCoefficient hn hΛ
    let U := |p.1|
    let S := U ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)
    let D := B0.toUV n '' B0.regionII n Λ uIn
    let O := bgSourceOutgoingLapse hn hΛ uIn
    let r := bgSourceOutgoingRadius hn hΛ uIn
    0 < partialV D r p ∧
      0 ≤ O p / partialV D r p * r p / partialV D r p ∧
      O p / partialV D r p * r p / partialV D r p ≤
        C ^ 4 * U ^ (b0c n ^ 2 + 1) / S ^ 2 := by
  intro C U S D O r
  have hC : 0 < C := bgSourceCoefficient_pos hn hΛ
  obtain ⟨_,_,_,_,_,Hrows,_⟩ := (bgSource_spec hn hΛ uIn hu).2.1
  obtain ⟨hrl,hrh,hvl,_,hol,hoh,_⟩ := Hrows p hp
  have hu0 : p.1 < 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    exact hq.2.1
  have hU : 0 < U := abs_pos.mpr hu0.ne
  have hS : 0 < S := by
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hU _) (by positivity)
  have hrv : 0 < partialV D r p := (mul_pos (inv_pos.mpr hC) hS).trans_le hvl
  have hr : 0 < r p := (mul_pos (inv_pos.mpr hC) hU).trans_le hrl
  have ho : 0 < O p :=
    (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos hU _)).trans_le hol
  have hSC : S ≤ C * partialV D r p := by
    calc
      S = C * (C⁻¹ * S) := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hvl hC.le
  have hi : (partialV D r p)⁻¹ ≤ C / S := by
    apply (le_div_iff₀ hS).2
    calc
      _ ≤ (partialV D r p)⁻¹ * (C * partialV D r p) :=
        mul_le_mul_of_nonneg_left hSC (inv_pos.mpr hrv).le
      _ = C := by field_simp
  have hpw : U ^ (b0c n ^ 2) * U = U ^ (b0c n ^ 2 + 1) := by
    rw [Real.rpow_add hU, Real.rpow_one]
  refine ⟨hrv,by positivity,?_⟩
  calc
    _ = O p * r p * ((partialV D r p)⁻¹) ^ 2 := by ring
    _ ≤ (C * U ^ (b0c n ^ 2)) * (C * U) * (C / S) ^ 2 := by
      gcongr
    _ = C ^ 4 * (U ^ (b0c n ^ 2) * U) / S ^ 2 := by ring
    _ = _ := by rw [hpw]

end CriticalCollapse.MiscBGB
