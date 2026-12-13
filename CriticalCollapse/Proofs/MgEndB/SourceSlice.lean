module

public import CriticalCollapse.Proofs.MgEndB.SourceSum
public import CriticalCollapse.Proofs.MgEndB.SourceMoments

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory

/-- H4MG-CLOSE L192–202: integrate the exact source majorant on any
radial subinterval, using full-slice H2 and the literal six constant terms. -/
theorem source_slice_integral {G wr Xr xi ps gp : ℝ → ℝ}
    {ε b B R ρ A At Λ δ c4 E S : ℝ}
    (hε : 0 < ε) (hεb : ε ≤ b) (hbB : b ≤ B) (hBR : B ≤ R) (hρ : 0 ≤ ρ)
    (hG : ContinuousOn G (Icc ε b)) (hwr : ContinuousOn wr (Icc ε b))
    (hXr : ContinuousOn Xr (Icc ε b)) (hxi : ContinuousOn xi (Icc ε b))
    (hps : ContinuousOn ps (Icc ε b)) (hgp : ContinuousOn gp (Icc ε b))
    (hiwr : IntervalIntegrable (fun y => y*wr y^2) volume 0 B)
    (hiXr : IntervalIntegrable (fun y => y*Xr y^2) volume 0 B)
    (hixi : IntervalIntegrable (fun y => xi y^2/y) volume 0 B)
    (hEwr : (∫ y in (0:ℝ)..B, y*wr y^2) ≤ E^2)
    (hEXr : (∫ y in (0:ℝ)..B, y*Xr y^2) ≤ S)
    (hExi : (∫ y in (0:ℝ)..B, xi y^2/y) ≤ E^2)
    (hpt : ∀ y ∈ Icc ε b, y^(1-ρ)*G y^2 ≤
      24*(3+A^2)^2*(A+At)^2*c4^2*y^(2+ρ) +
      96*|Λ|^2*(A+At)^4/δ^2*y^(4+ρ)*wr y^2 + 108*c4^2*y^6*Xr y^2 +
      60*c4^2*y^4*xi y^2 + 60*|Λ|^2*(1+A^2)^2*A^2/δ^2*c4^2*y^6 +
      240*|Λ|^2/δ^2*c4^2*y^10*Xr y^2 + 60*c4^2*y^5*gp y^2 + 240*c4^2*y^3*ps y^2) :
    (∫ y in ε..b, y^(1-ρ)*G y^2) ≤
      8*(3+A^2)^2*(A+At)^2*c4^2*R^(3+ρ) +
      96*|Λ|^2*(A+At)^4/δ^2*R^(3+ρ)*E^2 + 108*c4^2*R^5*S +
      60*c4^2*R^5*E^2 + 60*|Λ|^2*(1+A^2)^2*A^2/δ^2*c4^2*R^7 +
      240*|Λ|^2/δ^2*c4^2*R^9*S +
      60*c4^2*(∫ y in ε..b, y^5*gp y^2) + 240*c4^2*(∫ y in ε..b, y^3*ps y^2) := by
  have hR : 0 ≤ R := ((hε.le.trans hεb).trans hbB).trans hBR
  have hp (p:ℝ) : ContinuousOn (fun y:ℝ => y^p) (Icc ε b) :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (hε.trans_le hy.1).ne')
  have hI1 : (∫ y in ε..b, y^(2+ρ)) ≤ R^(3+ρ)/3 := by
    have hh := source_power_integral hε.le hεb (hbB.trans hBR) (show 0 ≤ 2+ρ by linarith)
    rw [show (2+ρ)+1 = 3+ρ by ring] at hh
    exact hh.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hR _) (by norm_num) (by linarith))
  have hI2 : (∫ y in ε..b, y^(4+ρ)*wr y^2) ≤ R^(3+ρ)*E^2 := by
    have hh := source_square_moment hε hεb hbB hBR (p := 3+ρ) (by linarith) hiwr hwr hEwr
    simpa only [show (3+ρ)+1 = 4+ρ by ring] using hh
  have hI3 : (∫ y in ε..b, y^6*Xr y^2) ≤ R^5*S := by
    have hh := source_square_moment hε hεb hbB hBR (p := 5) (by norm_num) hiXr hXr hEXr
    norm_num only [Real.rpow_ofNat] at hh
    exact hh
  have hI4 := source_xi_moment hε hεb hbB hBR hixi hxi hExi
  have hI5 : (∫ y in ε..b, y^6) ≤ R^7 := by
    have hh := source_power_integral hε.le hεb (hbB.trans hBR) (p := 6) (by norm_num)
    norm_num only [Real.rpow_ofNat] at hh
    exact hh.trans (div_le_self (pow_nonneg hR 7) (by norm_num))
  have hI6 : (∫ y in ε..b, y^10*Xr y^2) ≤ R^9*S := by
    have hh := source_square_moment hε hεb hbB hBR (p := 9) (by norm_num) hiXr hXr hEXr
    norm_num only [Real.rpow_ofNat] at hh
    exact hh
  let C1 : ℝ := 24*(3+A^2)^2*(A+At)^2*c4^2
  let f1 : ℝ → ℝ := fun y => y^(2+ρ)
  have hi1 : IntervalIntegrable f1 volume ε b :=
    (hp (2+ρ)).intervalIntegrable_of_Icc hεb
  have hc1 := hi1.const_mul C1
  let C2 : ℝ := 96*|Λ|^2*(A+At)^4/δ^2
  let f2 : ℝ → ℝ := fun y => y^(4+ρ)*wr y^2
  have hi2 : IntervalIntegrable f2 volume ε b :=
    ((hp (4+ρ)).mul (hwr.pow 2)).intervalIntegrable_of_Icc hεb
  have hc2 := hi2.const_mul C2
  let C3 : ℝ := 108*c4^2
  let f3 : ℝ → ℝ := fun y => y^6*Xr y^2
  have hi3 : IntervalIntegrable f3 volume ε b :=
    ((continuousOn_id.pow 6).mul (hXr.pow 2)).intervalIntegrable_of_Icc hεb
  have hc3 := hi3.const_mul C3
  let C4 : ℝ := 60*c4^2
  let f4 : ℝ → ℝ := fun y => y^4*xi y^2
  have hi4 : IntervalIntegrable f4 volume ε b :=
    ((continuousOn_id.pow 4).mul (hxi.pow 2)).intervalIntegrable_of_Icc hεb
  have hc4 := hi4.const_mul C4
  let C5 : ℝ := 60*|Λ|^2*(1+A^2)^2*A^2/δ^2*c4^2
  let f5 : ℝ → ℝ := fun y => y^6
  have hi5 : IntervalIntegrable f5 volume ε b :=
    (continuousOn_id.pow 6).intervalIntegrable_of_Icc hεb
  have hc5 := hi5.const_mul C5
  let C6 : ℝ := 240*|Λ|^2/δ^2*c4^2
  let f6 : ℝ → ℝ := fun y => y^10*Xr y^2
  have hi6 : IntervalIntegrable f6 volume ε b :=
    ((continuousOn_id.pow 10).mul (hXr.pow 2)).intervalIntegrable_of_Icc hεb
  have hc6 := hi6.const_mul C6
  let C7 : ℝ := 60*c4^2
  let f7 : ℝ → ℝ := fun y => y^5*gp y^2
  have hi7 : IntervalIntegrable f7 volume ε b :=
    ((continuousOn_id.pow 5).mul (hgp.pow 2)).intervalIntegrable_of_Icc hεb
  have hc7 := hi7.const_mul C7
  let C8 : ℝ := 240*c4^2
  let f8 : ℝ → ℝ := fun y => y^3*ps y^2
  have hi8 : IntervalIntegrable f8 volume ε b :=
    ((continuousOn_id.pow 3).mul (hps.pow 2)).intervalIntegrable_of_Icc hεb
  have hc8 := hi8.const_mul C8
  have hiG := ((hp (1-ρ)).mul (hG.pow 2)).intervalIntegrable_of_Icc (μ := volume) hεb
  have hm : (∫ y in ε..b, y^(1-ρ)*G y^2) ≤ ∫ y in ε..b, C1*f1 y + C2*f2 y + C3*f3 y + C4*f4 y + C5*f5 y + C6*f6 y + C7*f7 y + C8*f8 y := by
    apply intervalIntegral.integral_mono_on hεb hiG (((((((hc1.add hc2).add hc3).add hc4).add hc5).add hc6).add hc7).add hc8)
    intro y hy
    convert hpt y hy using 1 <;> dsimp only [C1,f1, C2,f2, C3,f3, C4,f4, C5,f5, C6,f6, C7,f7, C8,f8] <;> ring
  have he : (∫ y in ε..b, C1*f1 y + C2*f2 y + C3*f3 y + C4*f4 y + C5*f5 y + C6*f6 y + C7*f7 y + C8*f8 y) = C1*(∫ y in ε..b, f1 y) + C2*(∫ y in ε..b, f2 y) + C3*(∫ y in ε..b, f3 y) + C4*(∫ y in ε..b, f4 y) + C5*(∫ y in ε..b, f5 y) + C6*(∫ y in ε..b, f6 y) + C7*(∫ y in ε..b, f7 y) + C8*(∫ y in ε..b, f8 y) := by
    rw [intervalIntegral.integral_add ((((((hc1.add hc2).add hc3).add hc4).add hc5).add hc6).add hc7) hc8]
    rw [intervalIntegral.integral_add (((((hc1.add hc2).add hc3).add hc4).add hc5).add hc6) hc7]
    rw [intervalIntegral.integral_add ((((hc1.add hc2).add hc3).add hc4).add hc5) hc6]
    rw [intervalIntegral.integral_add (((hc1.add hc2).add hc3).add hc4) hc5]
    rw [intervalIntegral.integral_add ((hc1.add hc2).add hc3) hc4]
    rw [intervalIntegral.integral_add (hc1.add hc2) hc3]
    rw [intervalIntegral.integral_add hc1 hc2]
    simp only [intervalIntegral.integral_const_mul]
  rw [he] at hm
  have hb1 := mul_le_mul_of_nonneg_left hI1 (show 0 ≤ C1 by dsimp only [C1]; positivity)
  have hb2 := mul_le_mul_of_nonneg_left hI2 (show 0 ≤ C2 by dsimp only [C2]; positivity)
  have hb3 := mul_le_mul_of_nonneg_left hI3 (show 0 ≤ C3 by dsimp only [C3]; positivity)
  have hb4 := mul_le_mul_of_nonneg_left hI4 (show 0 ≤ C4 by dsimp only [C4]; positivity)
  have hb5 := mul_le_mul_of_nonneg_left hI5 (show 0 ≤ C5 by dsimp only [C5]; positivity)
  have hb6 := mul_le_mul_of_nonneg_left hI6 (show 0 ≤ C6 by dsimp only [C6]; positivity)
  dsimp only [C1,f1, C2,f2, C3,f3, C4,f4, C5,f5, C6,f6, C7,f7, C8,f8] at hm hb1 hb2 hb3 hb4 hb5 hb6
  ring_nf at hm hb1 hb2 hb3 hb4 hb5 hb6 ⊢
  linarith only [hm,hb1,hb2,hb3,hb4,hb5,hb6]

end CriticalCollapse.MgEndB
