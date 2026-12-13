module

public import CriticalCollapse.Proofs.H4Glue.ExteriorRecovery

@[expose] public section
namespace CriticalCollapse.H4Glue

private theorem jetWeight_fourth_0 {U w C z Y : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hY : |Y| ≤ C*U^(4*w+1/2))
    : |z*Y| ≤ C^3*U^(4*w) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w) = U^((-1/2:ℝ))*U^(4*w+1/2) := by
    conv_lhs => rw [show 4*w = ((-1/2:ℝ))+(4*w+1/2) by ring]
    simp only [Real.rpow_add hU]
  calc |z*Y| = |z| * |Y| := by simp only [abs_mul]
       _ ≤ (C*U^((-1/2:ℝ)))*(C*U^(4*w+1/2)) := by gcongr
       _ = C^2*U^(4*w) := by rw [he]; ring
       _ ≤ _ := by gcongr; norm_num

private theorem jetWeight_fourth_1 {U w C z s1 p3 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hs1 : |s1| ≤ C*U^(w+1/2))
    (hp3 : |p3| ≤ C*U^(3*w))
    : |z*s1*p3| ≤ C^3*U^(4*w) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w) = U^((-1/2:ℝ))*U^(w+1/2)*U^(3*w) := by
    conv_lhs => rw [show 4*w = ((-1/2:ℝ))+(w+1/2)+(3*w) by ring]
    simp only [Real.rpow_add hU]
  calc |z*s1*p3| = |z| * |s1| * |p3| := by simp only [abs_mul]
       _ ≤ (C*U^((-1/2:ℝ)))*(C*U^(w+1/2))*(C*U^(3*w)) := by gcongr
       _ = C^3*U^(4*w) := by rw [he]; ring

private theorem jetWeight_fourth_2 {U w C z s2 p2 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hs2 : |s2| ≤ C*U^(2*w+1/2))
    (hp2 : |p2| ≤ C*U^(2*w))
    : |z*s2*p2| ≤ C^3*U^(4*w) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w) = U^((-1/2:ℝ))*U^(2*w+1/2)*U^(2*w) := by
    conv_lhs => rw [show 4*w = ((-1/2:ℝ))+(2*w+1/2)+(2*w) by ring]
    simp only [Real.rpow_add hU]
  calc |z*s2*p2| = |z| * |s2| * |p2| := by simp only [abs_mul]
       _ ≤ (C*U^((-1/2:ℝ)))*(C*U^(2*w+1/2))*(C*U^(2*w)) := by gcongr
       _ = C^3*U^(4*w) := by rw [he]; ring

private theorem jetWeight_fourth_3 {U w C z s3 p1 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hs3 : |s3| ≤ C*U^(3*w+1/2))
    (hp1 : |p1| ≤ C*U^(w))
    : |z*s3*p1| ≤ C^3*U^(4*w) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(4*w) = U^((-1/2:ℝ))*U^(3*w+1/2)*U^(w) := by
    conv_lhs => rw [show 4*w = ((-1/2:ℝ))+(3*w+1/2)+(w) by ring]
    simp only [Real.rpow_add hU]
  calc |z*s3*p1| = |z| * |s3| * |p1| := by simp only [abs_mul]
       _ ≤ (C*U^((-1/2:ℝ)))*(C*U^(3*w+1/2))*(C*U^(w)) := by gcongr
       _ = C^3*U^(4*w) := by rw [he]; ring

/-- Graph node H4-EXT (H4-CHECK L237–246): the fourth transport
jet has the printed weight after multiplying the derived source rows.
For the fourth jet, Y is the differentiated transport integral and z is
the inverse positive square root. For the second jet this gives the
positive power that forces the trace at u=0 to vanish. -/
theorem h4Ext_fourth_jet_weight {U w C z Y s1 s2 s3 p1 p2 p3 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hz : |z| ≤ C*U^((-1/2:ℝ)))
    (hY : |Y| ≤ C*U^(4*w+1/2))
    (hs1 : |s1| ≤ C*U^(w+1/2))
    (hs2 : |s2| ≤ C*U^(2*w+1/2))
    (hs3 : |s3| ≤ C*U^(3*w+1/2))
    (hp1 : |p1| ≤ C*U^(w))
    (hp2 : |p2| ≤ C*U^(2*w))
    (hp3 : |p3| ≤ C*U^(3*w))
    : |1*z*Y-3*z*s1*p3-3*z*s2*p2-1*z*s3*p1| ≤ 8*C^3*U^(4*w) := by
  have hb0 := jetWeight_fourth_0 hU hC hz hY
  have hb1 := jetWeight_fourth_1 hU hC hz hs1 hp3
  have hb2 := jetWeight_fourth_2 hU hC hz hs2 hp2
  have hb3 := jetWeight_fourth_3 hU hC hz hs3 hp1
  let t0 : ℝ := 1*z*Y
  let t1 : ℝ := 3*z*s1*p3
  let t2 : ℝ := 3*z*s2*p2
  let t3 : ℝ := 1*z*s3*p1
  have ht0 : |t0| ≤ |t0| := le_rfl
  have ht1 : |t0-t1| ≤ |t0|+|t1| :=
    (abs_sub (t0) t1).trans (add_le_add ht0 le_rfl)
  have ht2 : |t0-t1-t2| ≤ |t0|+|t1|+|t2| :=
    (abs_sub (t0-t1) t2).trans (add_le_add ht1 le_rfl)
  have ht3 : |t0-t1-t2-t3| ≤ |t0|+|t1|+|t2|+|t3| :=
    (abs_sub (t0-t1-t2) t3).trans (add_le_add ht2 le_rfl)
  have hh : |1*z*Y-3*z*s1*p3-3*z*s2*p2-1*z*s3*p1| ≤ |1*z*Y|+|3*z*s1*p3|+|3*z*s2*p2|+|1*z*s3*p1| := ht3
  norm_num [abs_mul] at hh hb0 hb1 hb2 hb3
  simp only [one_mul]
  linarith only [hh,hb0,hb1,hb2,hb3]

private theorem jetWeight_second_0 {U w C s p3 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hs : |s| ≤ C*U^((1/2:ℝ)))
    (hp3 : |p3| ≤ C*U^(3*w))
    : |s*p3| ≤ C^2*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^((1/2:ℝ))*U^(3*w) := by
    conv_lhs => rw [show 3*w+1/2 = ((1/2:ℝ))+(3*w) by ring]
    simp only [Real.rpow_add hU]
  calc |s*p3| = |s| * |p3| := by simp only [abs_mul]
       _ ≤ (C*U^((1/2:ℝ)))*(C*U^(3*w)) := by gcongr
       _ = C^2*U^(3*w+1/2) := by rw [he]; ring

private theorem jetWeight_second_1 {U w C s1 p2 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hs1 : |s1| ≤ C*U^(w+1/2))
    (hp2 : |p2| ≤ C*U^(2*w))
    : |s1*p2| ≤ C^2*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(w+1/2)*U^(2*w) := by
    conv_lhs => rw [show 3*w+1/2 = (w+1/2)+(2*w) by ring]
    simp only [Real.rpow_add hU]
  calc |s1*p2| = |s1| * |p2| := by simp only [abs_mul]
       _ ≤ (C*U^(w+1/2))*(C*U^(2*w)) := by gcongr
       _ = C^2*U^(3*w+1/2) := by rw [he]; ring

private theorem jetWeight_second_2 {U w C s2 p1 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hs2 : |s2| ≤ C*U^(2*w+1/2))
    (hp1 : |p1| ≤ C*U^(w))
    : |s2*p1| ≤ C^2*U^(3*w+1/2) := by
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have he : U^(3*w+1/2) = U^(2*w+1/2)*U^(w) := by
    conv_lhs => rw [show 3*w+1/2 = (2*w+1/2)+(w) by ring]
    simp only [Real.rpow_add hU]
  calc |s2*p1| = |s2| * |p1| := by simp only [abs_mul]
       _ ≤ (C*U^(2*w+1/2))*(C*U^(w)) := by gcongr
       _ = C^2*U^(3*w+1/2) := by rw [he]; ring

/-- Graph node H4-EXT (H4-CHECK L237–246): the second transport
jet has the printed weight after multiplying the derived source rows.
For the fourth jet, Y is the differentiated transport integral and z is
the inverse positive square root. For the second jet this gives the
positive power that forces the trace at u=0 to vanish. -/
theorem h4Ext_second_jet_weight {U w C s s1 s2 p1 p2 p3 : ℝ}
    (hU : 0 < U) (hC : 1 ≤ C)
    (hs : |s| ≤ C*U^((1/2:ℝ)))
    (hs1 : |s1| ≤ C*U^(w+1/2))
    (hs2 : |s2| ≤ C*U^(2*w+1/2))
    (hp1 : |p1| ≤ C*U^(w))
    (hp2 : |p2| ≤ C*U^(2*w))
    (hp3 : |p3| ≤ C*U^(3*w))
    : |1*s*p3+2*s1*p2+1*s2*p1| ≤ 4*C^2*U^(3*w+1/2) := by
  have hb0 := jetWeight_second_0 hU hC hs hp3
  have hb1 := jetWeight_second_1 hU hC hs1 hp2
  have hb2 := jetWeight_second_2 hU hC hs2 hp1
  let t0 : ℝ := 1*s*p3
  let t1 : ℝ := 2*s1*p2
  let t2 : ℝ := 1*s2*p1
  have ht0 : |t0| ≤ |t0| := le_rfl
  have ht1 : |t0+t1| ≤ |t0|+|t1| :=
    (abs_add_le (t0) t1).trans (add_le_add ht0 le_rfl)
  have ht2 : |t0+t1+t2| ≤ |t0|+|t1|+|t2| :=
    (abs_add_le (t0+t1) t2).trans (add_le_add ht1 le_rfl)
  have hh : |1*s*p3+2*s1*p2+1*s2*p1| ≤ |1*s*p3|+|2*s1*p2|+|1*s2*p1| := ht2
  norm_num [abs_mul] at hh hb0 hb1 hb2
  simp only [one_mul]
  linarith only [hh,hb0,hb1,hb2]

end CriticalCollapse.H4Glue
