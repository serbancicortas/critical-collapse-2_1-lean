module

public import CriticalCollapse.Proofs.H4Glue.SqrtJets
public import CriticalCollapse.Proofs.H4Glue.SqrtBound

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

private theorem sqrtWeight_1_0 {U w C r1 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r1*z| ≤ C^8*U^(1*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(1*w+1/2) = U^(w+1)*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 1*w+1/2 = (w+1)+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r1*z| = |r1| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^2*U^(1*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_2_0 {U w C r2 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r2*z| ≤ C^8*U^(2*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(2*w+1/2) = U^(2*w+1)*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 2*w+1/2 = (2*w+1)+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r2*z| = |r2| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(2*w+1))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^2*U^(2*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_2_1 {U w C r1 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r1*r1*z*z*z| ≤ C^8*U^(2*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(2*w+1/2) = U^(w+1)*U^(w+1)*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 2*w+1/2 = (w+1)+(w+1)+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r1*r1*z*z*z| = |r1| * |r1| * |z| * |z| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1))*(C*U^(w+1))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^5*U^(2*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_3_0 {U w C r3 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r3*z| ≤ C^8*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(3*w+1)*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w+1/2 = (3*w+1)+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r3*z| = |r3| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(3*w+1))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^2*U^(3*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_3_1 {U w C r1 r2 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r1*r2*z*z*z| ≤ C^8*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(w+1)*U^(2*w+1)*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w+1/2 = (w+1)+(2*w+1)+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r1*r2*z*z*z| = |r1| * |r2| * |z| * |z| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1))*(C*U^(2*w+1))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^5*U^(3*w+1/2) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem sqrtWeight_3_2 {U w C r1 z : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |r1*r1*r1*z*z*z*z*z| ≤ C^8*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(w+1)*U^(w+1)*U^(w+1)*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ))*U^((-1/2:ℝ)) := by
    conv_lhs => rw [show 3*w+1/2 = (w+1)+(w+1)+(w+1)+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ))+((-1/2:ℝ)) by ring]
    simp only [Real.rpow_add hU]
  calc |r1*r1*r1*z*z*z*z*z| = |r1| * |r1| * |r1| * |z| * |z| * |z| * |z| * |z| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1))*(C*U^(w+1))*(C*U^(w+1))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ)))*(C*U^((-1/2:ℝ))) := by gcongr
       _ = C^8*U^(3*w+1/2) := by rw [he]; ring

private theorem sqrtWeight_total_1 {U w C r1 r2 r3 z : ℝ} (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r1*z| ≤ 2*C^8*U^(1*w+1/2) := by
  have hb0 := sqrtWeight_1_0 hU hC hr1 hz
  have ht : |(1/2:ℝ)*r1*z| = (1/2:ℝ)*|r1| * |z| := by simp only [abs_mul]; norm_num
  simp only [abs_mul] at hb0
  have hnonneg : 0 ≤ C^8*U^(1*w+1/2) := by positivity
  try simp only [one_mul] at hnonneg hb0 ⊢
  linarith only [ht,hb0,hnonneg]

private theorem sqrtWeight_total_2 {U w C r1 r2 r3 z : ℝ} (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r2*z-(1/4:ℝ)*r1*r1*z*z*z| ≤ 2*C^8*U^(2*w+1/2) := by
  have hb0 := sqrtWeight_2_0 hU hC hr2 hz
  have hb1 := sqrtWeight_2_1 hU hC hr1 hz
  let t0 : ℝ := (1/2:ℝ)*r2*z
  let t1 : ℝ := (1/4:ℝ)*r1*r1*z*z*z
  have ht1 := abs_sub t0 t1
  have ht := ht1
  change |(1/2:ℝ)*r2*z-(1/4:ℝ)*r1*r1*z*z*z| ≤ |(1/2:ℝ)*r2*z|+|(1/4:ℝ)*r1*r1*z*z*z| at ht
  norm_num only [abs_mul] at ht
  simp only [abs_mul] at hb0 hb1
  have hnonneg : 0 ≤ C^8*U^(2*w+1/2) := by positivity
  try simp only [one_mul] at hnonneg hb0 ⊢
  linarith only [ht,hb0,hb1,hnonneg]

private theorem sqrtWeight_total_3 {U w C r1 r2 r3 z : ℝ} (hU : 0 < U) (hC : 1 ≤ C)
    (hr1 : |r1| ≤ C*U^(w+1))
    (hr2 : |r2| ≤ C*U^(2*w+1))
    (hr3 : |r3| ≤ C*U^(3*w+1))
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    : |(1/2:ℝ)*r3*z-(3/4:ℝ)*r1*r2*z*z*z+(3/8:ℝ)*r1*r1*r1*z*z*z*z*z| ≤ 2*C^8*U^(3*w+1/2) := by
  have hb0 := sqrtWeight_3_0 hU hC hr3 hz
  have hb1 := sqrtWeight_3_1 hU hC hr1 hr2 hz
  have hb2 := sqrtWeight_3_2 hU hC hr1 hz
  let t0 : ℝ := (1/2:ℝ)*r3*z
  let t1 : ℝ := (3/4:ℝ)*r1*r2*z*z*z
  let t2 : ℝ := (3/8:ℝ)*r1*r1*r1*z*z*z*z*z
  have ht1 := abs_sub t0 t1
  have ht := (abs_add_le (t0-t1) t2).trans (add_le_add ht1 le_rfl)
  change |(1/2:ℝ)*r3*z-(3/4:ℝ)*r1*r2*z*z*z+(3/8:ℝ)*r1*r1*r1*z*z*z*z*z| ≤ |(1/2:ℝ)*r3*z|+|(3/4:ℝ)*r1*r2*z*z*z|+|(3/8:ℝ)*r1*r1*r1*z*z*z*z*z| at ht
  norm_num only [abs_mul] at ht
  simp only [abs_mul] at hb0 hb1 hb2
  have hnonneg : 0 ≤ C^8*U^(3*w+1/2) := by positivity
  try simp only [one_mul] at hnonneg hb0 ⊢
  linarith only [ht,hb0,hb1,hb2,hnonneg]

/-- Graph node H4-EXT (H4-CHECK L237–246): the first three square
root jet weights are derived from the three radius rows and the positive
radius lower bound. All constants are chosen before the point. -/
theorem h4Ext_sqrt_jet_bounds {a b x U w C : ℝ} {r : ℝ → ℝ}
    (hab : a < b) (hr : ContDiffOn ℝ 3 r (Icc a b))
    (hpos : ∀ y ∈ Icc a b, 0 < r y) (hx : x ∈ Icc a b)
    (hU : 0 < U) (hC : 2 ≤ C) (hrad : U/4 ≤ r x)
    (hr1 : |derivWithin r (Icc a b) x| ≤ C*U^(w+1))
    (hr2 : |iteratedDerivWithin 2 r (Icc a b) x| ≤ C*U^(2*w+1))
    (hr3 : |iteratedDerivWithin 3 r (Icc a b) x| ≤ C*U^(3*w+1)) :
    |derivWithin (fun y => Real.sqrt (r y)) (Icc a b) x| ≤ 2*C^8*U^(w+1/2) ∧
    |iteratedDerivWithin 2 (fun y => Real.sqrt (r y)) (Icc a b) x| ≤ 2*C^8*U^(2*w+1/2) ∧
    |iteratedDerivWithin 3 (fun y => Real.sqrt (r y)) (Icc a b) x| ≤ 2*C^8*U^(3*w+1/2) := by
  have hj := h4Ext_sqrt_jets hab hr hpos hx
  dsimp only at hj
  have hz : |(Real.sqrt (r x))⁻¹| ≤ C*U^(-1/2:ℝ) := by
    simpa only [neg_div] using h4Rii_invSqrt_bound hU hC hrad
  have hC1 : 1 ≤ C := le_trans (by norm_num) hC
  rw [hj.1,hj.2.1,hj.2.2]
  constructor
  · simpa only [one_mul] using sqrtWeight_total_1 hU hC1 hr1 hr2 hr3 hz
  constructor
  · simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using sqrtWeight_total_2 hU hC1 hr1 hr2 hr3 hz
  · simpa only [pow_succ,pow_zero,mul_one,one_mul,mul_assoc] using sqrtWeight_total_3 hU hC1 hr1 hr2 hr3 hz

end CriticalCollapse.H4Glue
