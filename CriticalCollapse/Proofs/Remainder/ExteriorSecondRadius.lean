module

public import CriticalCollapse.Proofs.Remainder.ExteriorRayScale

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-D2, EXTE-CLOSE §5.1 (T-rVV): the second radius
difference on the actual closed rectangle, from the first lapse-jet
bound and the complete indicated first-order size/difference rows.
The Ray equation and the corrected positive anomaly are internal. -/
theorem extD2_radius_from_estimates {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) :
    ∃ K > 0, ∀ a b W Λ β η ε : ℝ,
      b < 0 → -1 ≤ a → 0 ≤ β → 0 ≤ η → ε ∈ Icc 0 1 →
      ∀ Ω r φ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) Ω r φ →
      IsDoubleNullSolution 2 Λ (Icc a b ×ˢ Icc 0 W) ΩE rE φE →
      let Q := Icc a b ×ˢ Icc 0 W
      (∀ p ∈ Q,
        |partialV Q (fun z => Real.log (ΩE z)) p| ≤ S*|p.1|^β ∧
        |partialV Q r p| ≤ S*|p.1|^(β+1) ∧ |r p| ≤ S*|p.1| ∧
        |partialV Q φE p| ≤ S*|p.1|^β ∧ |partialV Q φ p| ≤ S*|p.1|^β) →
      (∀ p ∈ Q,
        |partialV Q rE p-partialV Q r p| ≤ D*ε*|p.1|^(β+1-η) ∧
        |partialV Q (fun z => Real.log (ΩE z)) p-partialV Q (fun z => Real.log (Ω z)) p| ≤
          D*ε*|p.1|^(β-η) ∧
        |rE p-r p| ≤ D*ε*|p.1|^(β+1-η) ∧
        |partialV Q φE p-(1-ε)*partialV Q φ p| ≤ D*ε*|p.1|^(β-η)) →
      ∀ p ∈ Q, |partialV Q (partialV Q rE) p-partialV Q (partialV Q r) p| ≤
        K*ε*|p.1|^(2*β+1-η) := by
  obtain ⟨K,hK,H⟩ := exterior_ray_scale S D hS hD
  refine ⟨K,hK,?_⟩
  intro a b W Λ β η ε hb ha hβ hη hε Ω r φ ΩE rE φE hs he Q hsize hdiff p hp
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hx1 : |p.1| ≤ 1 := by rw [abs_of_neg (hp.1.2.trans_lt hb)]; linarith only [ha,hp.1.1]
  let w := ε*|p.1|^(-η)
  have wEq (s : ℝ) : ε*|p.1|^(s-η) = w*|p.1|^s := by
    dsimp only [w]
    rw [mul_assoc,← Real.rpow_add hx]
    congr 1
    ring
  have hew : ε ≤ w := by
    have H := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show -η ≤ (0:ℝ) by linarith)
    simp only [Real.rpow_zero] at H
    calc
      ε = ε*1 := by ring
      _ ≤ ε*|p.1|^(-η) := mul_le_mul_of_nonneg_left H hε.1
  obtain ⟨hω,hrv,hr,hfE,hf⟩ := hsize p hp
  obtain ⟨hRV,hδω,hR,hdf⟩ := hdiff p hp
  have cvt {y A s : ℝ} (hh : |y| ≤ A*ε*|p.1|^(s-η)) : |y| ≤ A*w*|p.1|^s := by
    calc
      _ ≤ A*ε*|p.1|^(s-η) := hh
      _ = _ := by rw [mul_assoc,wEq]; ring
  have HH := H |p.1| β ε w
    (partialV Q (fun z => Real.log (ΩE z)) p)
    (partialV Q rE p-partialV Q r p)
    (partialV Q (fun z => Real.log (ΩE z)) p-partialV Q (fun z => Real.log (Ω z)) p)
    (partialV Q r p) (rE p-r p) (r p) (partialV Q φE p) (partialV Q φ p)
    (partialV Q φE p-(1-ε)*partialV Q φ p)
    (partialV Q (partialV Q rE) p-partialV Q (partialV Q r) p)
    hx hx1 hβ hε hew hω (cvt hRV) (cvt hδω) hrv (cvt hR) hr hfE hf (cvt hdf)
    (exterior_ray_difference hs he hp hp)
  exact HH.trans_eq (by rw [mul_assoc,← wEq]; ring)

end CriticalCollapse.Remainder
