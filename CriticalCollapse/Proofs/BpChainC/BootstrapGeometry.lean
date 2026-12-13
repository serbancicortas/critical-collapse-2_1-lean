module

public import CriticalCollapse.Proofs.BpChainC.BootstrapEnergy
public import CriticalCollapse.Proofs.BpChainB.FieldGeometry

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology MeasureTheory Model2

/-- BP-PERT#improve-A0-A2-A1,: integrating
the actual wave-radius equation proves the full incoming derivative range.
The upper bound on its magnitude uses precisely S4. -/
theorem bpPert_du_bounds {L u v b g U A : ℝ} {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hL : 0 ≤ L) (hv : 0 ≤ v) (hg : 0 ≤ g) (hA : 0 ≤ A)
    (hU : |u| ≤ U) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hpi : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior D))
    (hr : ∀ t ∈ Icc 0 v, 0 ≤ r (u,t) ∧ r (u,t) ≤ |u|)
    (hgamma : ∀ t ∈ Icc 0 v, 0 ≤ renormLapse D O r (u,t) ∧
      renormLapse D O r (u,t) ≤ 2*g)
    (hdv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t) ∧
      partialV D r (u,t) ≤ 10*Real.exp (-b))
    (hbg : Real.exp (-b)*g ≤ 2*A)
    (hnorm : partialU D r (u,0) = -1/2)
    (hS4 : 20*L*U*A*v ≤ 1/2) :
    -1 ≤ partialU D r (u,v) ∧ partialU D r (u,v) ≤ -1/2 ∧
      (1/2 : ℝ) ≤ |partialU D r (u,v)| ∧ |partialU D r (u,v)| ≤ 1 := by
  have hUnonneg : 0 ≤ U := (abs_nonneg u).trans hU
  have hdneg := bpPert_du_negative hs hL hv hseg hpi
    (fun t ht => (hr t ht).1) (fun t ht => (hdv t ht).1) hnorm
  have hprim := BpChainB.duRadius_primitive hs hv hseg hpi (fun t ht => (hdv t ht).1.ne')
  have hrc := hs.2.2.2.1.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hgc := (BpChainB.gamma_continuousOn hs (S := (fun t : ℝ => (u,t)) '' Icc 0 v)
    (by rintro _ ⟨t,ht,rfl⟩; exact hseg t ht)
    (by rintro _ ⟨t,ht,rfl⟩; exact (hdv t ht).1.ne')).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => mem_image_of_mem _ ht)
  have hdvc := (DoubleNull.contDiffOn_partialV (n := 1)
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hseg
  have hC : ContinuousOn (fun t => -(L/2)*r (u,t)*renormLapse D O r (u,t)*partialV D r (u,t))
      (Icc 0 v) := ((continuousOn_const.mul hrc).mul hgc).mul hdvc
  have hi := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun _ => -(20*L*U*A)) hv
    (continuousOn_const.intervalIntegrable_of_Icc hv) (hC.intervalIntegrable_of_Icc hv) (fun t ht => ?_)
  · simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
    rw [hnorm] at hprim
    have hdlo : -1 ≤ partialU D r (u,v) := by nlinarith only [hi,hprim,hS4]
    have hdn : partialU D r (u,v) < 0 := by linarith
    rw [abs_of_neg hdn]
    exact ⟨hdlo,hdneg,by linarith,by linarith⟩
  · have hprod : r (u,t)*renormLapse D O r (u,t)*partialV D r (u,t) ≤ 40*U*A := by
      calc
        _ ≤ |u| *(2*g)*(10*Real.exp (-b)) := by
          apply mul_le_mul
          · exact mul_le_mul (hr t ht).2 (hgamma t ht).2 (hgamma t ht).1 (abs_nonneg _)
          · exact (hdv t ht).2
          · exact (hdv t ht).1.le
          · positivity
        _ = 20*|u| *(Real.exp (-b)*g) := by ring
        _ ≤ 20*U*(2*A) := mul_le_mul
          (mul_le_mul_of_nonneg_left hU (by norm_num)) hbg (by positivity) (by positivity)
        _ = _ := by ring
    have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ L/2 by positivity)
    nlinarith only [hm]

/-- BP-PERT#improve-A0-A2-A1, L.666: the actual radius increment
is nonnegative and at most 10 v exp(-b), including the zero-height edge. -/
theorem bpPert_radius_difference {L u v b : ℝ} {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hdv : ∀ t ∈ Icc 0 v, 0 ≤ partialV D r (u,t) ∧ partialV D r (u,t) ≤ 10*Real.exp (-b)) :
    0 ≤ r (u,v)-r (u,0) ∧ r (u,v)-r (u,0) ≤ 10*v*Real.exp (-b) := by
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hc := (DoubleNull.contDiffOn_partialV (n := 0) hr1 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hi := Energy2.integral_partialV_segment hs.2.1 hr1 (a := 0) (b := v) (u := u)
    (by simpa only [uIcc_of_le hv] using hseg)
  have hlo := intervalIntegral.integral_nonneg (μ := volume) hv (fun t ht => (hdv t ht).1)
  have hhi := intervalIntegral.integral_mono_on (μ := volume) hv
    (hc.intervalIntegrable_of_Icc hv) intervalIntegrable_const (fun t ht => (hdv t ht).2)
  simp only [Function.comp_apply,id_eq] at hlo hhi
  rw [hi] at hlo hhi
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hhi
  exact ⟨hlo,by nlinarith only [hhi]⟩

/-- BP-PERT#improve-A0-A2-A1, L.669-672: the sharper one-third
power in the actual lapse difference, before weakening it to A2's one-fourth. -/
theorem bpPert_gamma_oneThird {L u v b g : ℝ} {D : Set (ℝ × ℝ)}
    {O r phi : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r phi)
    (hv : 0 ≤ v) (hg : 0 < g)
    (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hr : ∀ t ∈ Icc 0 v, 0 < r (u,t))
    (hdv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t))
    (hzero : renormLapse D O r (u,0) = g)
    (hE : (∫ t in (0 : ℝ)..v, renormDvPhi D r phi (u,t)^2 * partialV D r (u,t)) ≤
      Real.exp (-b)*v^(1/3 : ℝ)*|u| * g)
    (hsmall : Real.exp (-b)*v^(1/3 : ℝ)*|u| * g ≤ 1) :
    0 ≤ renormLapse D O r (u,v)-g ∧ renormLapse D O r (u,v)-g ≤
      2*Real.exp (-b)*v^(1/3 : ℝ)*|u| * g^2 := by
  have hh := BpChainB.bpPert_initialData_lapse_ratio hs hv hseg hr hdv (hE.trans hsmall)
  rw [hzero] at hh
  have hlo := mul_le_mul_of_nonneg_right hh.1 hg.le
  have hhi := mul_le_mul_of_nonneg_right hh.2 hg.le
  have he := mul_le_mul_of_nonneg_right hE (show 0 ≤ 2*g by positivity)
  field_simp at hlo hhi
  constructor <;> nlinarith only [hlo,hhi,he]

/-- BP-PERT#improve-A0-A2-A1, L.674-679: integrate the actual
radius/lapse product difference. Its second coefficient is 32 A, with
no factor L. The source s primitive supplies the cancellation of L. -/
theorem bpPert_blueshift_increment {L a u v A : ℝ} {r g : ℝ × ℝ → ℝ}
    {gamma b : ℝ → ℝ} (hL : 0 < L) (hu : u ∈ Ico a 0) (hv : 0 ≤ v)
    (hA : 0 ≤ A) (hgc : ContinuousOn gamma (Icc a u))
    (hrc : ContinuousOn (fun t => r (t,v)) (Icc a u))
    (hglc : ContinuousOn (fun t => g (t,v)) (Icc a u))
    (hb : ContinuousOn b (Icc a u))
    (hgamma : ∀ t ∈ Icc a u, 0 ≤ gamma t)
    (hbg : ∀ t ∈ Icc a u, Real.exp (-b t)*gamma t ≤ 2*A)
    (hrange : ∀ t ∈ Icc a u, 0 ≤ r (t,v) ∧ r (t,v) ≤ |t|)
    (hrdiff : ∀ t ∈ Icc a u, 0 ≤ r (t,v)-|t|/2 ∧
      r (t,v)-|t|/2 ≤ 10*v*Real.exp (-b t))
    (hgrange : ∀ t ∈ Icc a u, 0 ≤ g (t,v)-gamma t ∧
      g (t,v)-gamma t ≤ 2*Real.exp (-b t)*v^(1/3 : ℝ)*|t| * (gamma t)^2) :
    0 ≤ (∫ t in a..u, (L/2)*(r (t,v)*g (t,v)-(|t|/2)*gamma t)) ∧
    (∫ t in a..u, (L/2)*(r (t,v)*g (t,v)-(|t|/2)*gamma t)) ≤
      20*L*A*|a| * v + 32*A*v^(1/3 : ℝ)*(∫ t in a..u, (L/16)*t^2*gamma t) := by
  have hc : ContinuousOn (fun t => (L/2)*(r (t,v)*g (t,v)-(|t|/2)*gamma t)) (Icc a u) :=
    continuousOn_const.mul ((hrc.mul hglc).sub ((continuousOn_id.abs.div_const 2).mul hgc))
  have hbase : ContinuousOn (fun t => 20*L*A*v+(32*A*v^(1/3 : ℝ))*((L/16)*t^2*gamma t))
      (Icc a u) := by fun_prop
  have hpoint : ∀ t ∈ Icc a u,
      0 ≤ (L/2)*(r (t,v)*g (t,v)-(|t|/2)*gamma t) ∧
      (L/2)*(r (t,v)*g (t,v)-(|t|/2)*gamma t) ≤
        20*L*A*v+(32*A*v^(1/3 : ℝ))*((L/16)*t^2*gamma t) := by
    intro t ht
    have hid : r (t,v)*g (t,v)-(|t|/2)*gamma t =
        r (t,v)*(g (t,v)-gamma t)+(r (t,v)-|t|/2)*gamma t := by ring
    constructor
    · rw [hid]
      exact mul_nonneg (by positivity) (add_nonneg
        (mul_nonneg (hrange t ht).1 (hgrange t ht).1)
        (mul_nonneg (hrdiff t ht).1 (hgamma t ht)))
    · have hrpart := mul_le_mul_of_nonneg_right (hrdiff t ht).2 (hgamma t ht)
      have hgpart := mul_le_mul (hrange t ht).2 (hgrange t ht).2
        (hgrange t ht).1 (abs_nonneg t)
      have hbg1 := mul_le_mul_of_nonneg_left (hbg t ht) (show 0 ≤ 10*v by positivity)
      have hbg2 := mul_le_mul_of_nonneg_left (hbg t ht)
        (show 0 ≤ 2*v^(1/3 : ℝ)*t^2*gamma t by positivity [hgamma t ht])
      rw [← sq_abs t] at hbg2
      have hfirst : (r (t,v)-|t|/2)*gamma t ≤ 20*A*v := by nlinarith only [hrpart,hbg1]
      have hsecond : r (t,v)*(g (t,v)-gamma t) ≤ 4*A*v^(1/3 : ℝ)*t^2*gamma t := by
        rw [← sq_abs t]
        nlinarith only [hgpart,hbg2]
      have hm := mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (show 0 ≤ L/2 by positivity)
      rw [hid]
      nlinarith only [hm,mul_nonneg (show 0 ≤ L*A by positivity) hv]
  refine ⟨intervalIntegral.integral_nonneg hu.1 (fun t ht => (hpoint t ht).1),?_⟩
  have hi := intervalIntegral.integral_mono_on (μ := volume) hu.1
    (hc.intervalIntegrable_of_Icc hu.1) (hbase.intervalIntegrable_of_Icc hu.1) (fun t ht => (hpoint t ht).2)
  rw [intervalIntegral.integral_add
    (f := fun _ => 20*L*A*v) (g := fun t => (32*A*v^(1/3 : ℝ))*((L/16)*t^2*gamma t))
    intervalIntegrable_const
    ((continuousOn_const.mul (show ContinuousOn (fun t => (L/16)*t^2*gamma t) (Icc a u) by fun_prop)).intervalIntegrable_of_Icc hu.1),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul] at hi
  have hlen : u-a ≤ |a| := by
    rw [abs_of_neg (hu.1.trans_lt hu.2)]
    linarith [hu.2]
  have hm := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 20*L*A*v by positivity)
  simp only [intervalIntegral.integral_const_mul] at hi ⊢
  nlinarith only [hi,hm]

end CriticalCollapse.BpChainC
