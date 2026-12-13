module

public import CriticalCollapse.Proofs.Ria279.C3PhiIntegrationFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull Rij276

/-- Graph node RIB-C3PHI, B23b bulk integral (RI-GAPS-B L314–321):
a continuous off-centre integrand with the P-G2 majorant is integrable
up to Gamma. Its absolute integral on every subinterval has the same
8 C sqrt(r) T2 bound as the whole incoming segment. This is the
integration step, with the quantitative P-G2 input stated explicitly. -/
theorem ribC3phi_bulk_subinterval5 {r g : ℝ → ℝ} {u v a b R C T : ℝ}
    (huv : u ≤ v) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hg : ContinuousOn g (Ioo u v))
    (hr : ∀ s ∈ Ioo u v, (v-s)/4 ≤ r s)
    (hgap : v-u ≤ 4*R)
    (hbound : ∀ s ∈ Ioo u v, |g s| ≤ C/Real.sqrt (r s)*T) :
    IntervalIntegrable g volume u v ∧
      (∫ s in a..b, |g s|) ≤ 8*C*Real.sqrt R*T := by
  let B := fun s : ℝ => (2*C*T)*(v-s)^(-(1:ℝ)/2)
  have hBi : IntervalIntegrable B volume u v := (incoming_sqrt_kernel u v).1.const_mul _
  have hBn (s : ℝ) (hs : s ∈ Ioc u v) : 0 ≤ B s :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
  have hdom (s : ℝ) (hs : s ∈ Ioo u v) : |g s| ≤ B s := by
    have hi := inverse_sqrt_radius_bound (sub_pos.mpr hs.2) (hr s hs)
    have hm := mul_le_mul_of_nonneg_left hi (mul_nonneg hC hT)
    calc
      _ ≤ C/Real.sqrt (r s)*T := hbound s hs
      _ ≤ C*T*(2*(v-s)^(-(1:ℝ)/2)) := by convert hm using 1; ring
      _ = _ := by ring
  have hgi : IntervalIntegrable g volume u v := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).2
    have hki := (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).1 hBi
    apply hki.mono' (hg.aestronglyMeasurable measurableSet_Ioo)
    apply (ae_restrict_iff' measurableSet_Ioo).2
    exact ae_of_all _ fun s hs => by simpa only [Real.norm_eq_abs] using hdom s hs
  refine ⟨hgi,?_⟩
  have hsub : uIcc a b ⊆ uIcc u v := by
    rw [uIcc_of_le hab,uIcc_of_le huv]
    exact Icc_subset_Icc hua hbv
  have hgab : IntervalIntegrable (fun s => |g s|) volume a b := by
    simpa only [Real.norm_eq_abs] using hgi.norm.mono_set hsub
  have hBab := hBi.mono_set hsub
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hgab hBab
    (fun s hs => hdom s ⟨hua.trans_lt hs.1,hs.2.trans_le hbv⟩)
  have hbulk := intervalIntegral.integral_mono_interval hua hab hbv
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hBn)) hBi
  have hex : (∫ s in u..v, B s) = 4*C*T*Real.sqrt (v-u) := by
    rw [show B = (fun s => (2*C*T)*(v-s)^(-(1:ℝ)/2)) from rfl,
      intervalIntegral.integral_const_mul,(incoming_sqrt_kernel u v).2]
    ring
  have hsqrt : Real.sqrt (v-u) ≤ 2*Real.sqrt R := by
    have h1 := Real.sq_sqrt (sub_nonneg.mpr huv)
    have h2 := Real.sq_sqrt hR
    nlinarith only [h1,h2,hgap,Real.sqrt_nonneg (v-u),Real.sqrt_nonneg R]
  have hm := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 4*C*T by positivity)
  calc
    _ ≤ ∫ s in a..b, B s := hmono
    _ ≤ ∫ s in u..v, B s := hbulk
    _ = 4*C*T*Real.sqrt (v-u) := hex
    _ ≤ 4*C*T*(2*Real.sqrt R) := hm
    _ = _ := by ring

end CriticalCollapse.Ria279
