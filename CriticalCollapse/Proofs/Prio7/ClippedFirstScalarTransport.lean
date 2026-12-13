module

public import CriticalCollapse.Proofs.Rij276.ScalarFirst

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull CentreExt Rij276 MeasureTheory Filter Topology

/-- Graph node R63B-4, rows K1d–f (RR-63B-STEPS §5.2).
Integrate the weighted equation on the outgoing segment from the centre
and on the incoming segment from its actual clipped endpoint. The incoming
datum is retained, and the integrable centre singularity is bounded on
the full segment even when the transport stops at the cone. -/
theorem r63b4_clippedFirstScalarTransport {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u v b d δ A B E J : ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (huv : u < v) (hvb : v < 0) (hub : u ≤ b) (hbv : b ≤ v)
    (hd : d ∈ Ico (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hsegU : ∀ s ∈ Icc u b, (s,v) ∈ D)
    (hsegV : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hpi : ∀ t ∈ Ioo u v, (u,t) ∈ closure (interior D))
    (hgap : ∀ q ∈ D, (q.2-q.1)/4 ≤ r q)
    (hr0 : ∀ q ∈ D, 0 ≤ r q)
    (hrmaxU : ∀ s ∈ Icc u b, r (s,v) ≤ r (u,v))
    (hrmaxV : ∀ t ∈ Icc u v, r (u,t) ≤ r (u,v))
    (hru : ∀ q ∈ D, |partialU D r q| ≤ 3/4)
    (hrv : ∀ q ∈ D, |partialV D r q| ≤ 3/4)
    (hf0 : ∀ q ∈ D, |f q| ≤ 2*E*r q*|q.1|^δ)
    (hcenter : r (u,u) = 0) :
    let w := fun p => Real.sqrt (r p)*f p
    (∀ q ∈ D, q.1 < q.2 →
      |partialU D (partialV D w) q| ≤
        A*Real.sqrt (r q)*(|q.1|/|q.2|)^d+B*|q.1|^δ/Real.sqrt (r q)) →
    |partialV D w (b,v)| ≤ Real.sqrt (r (u,v))*J →
    |partialU D f (u,v)| ≤ A/(1-d)*|u|+(8*B+E)*|u|^δ ∧
    |partialV D f (u,v)| ≤ A*(|u|/|v|)^d*|u|+(8*B+E)*|u|^δ+J := by
  intro w hw hbd
  have hp := hsegV v ⟨huv.le,le_rfl⟩
  have hu := huv.trans hvb
  have hR : 0 < r (u,v) := lt_of_lt_of_le (by linarith only [huv]) (hgap _ hp)
  have h4 : v-u ≤ 4*r (u,v) := by linarith only [hgap _ hp]
  have hzero : ∀ q ∈ D, r q = 0 → f q = 0 := by
    intro q hq h
    exact abs_eq_zero.mp (le_antisymm (by simpa [h] using hf0 q hq) (abs_nonneg _))
  have hUb (t : ℝ) (ht : t ∈ Ioo u v) :
      |partialV D (partialU D w) (u,t)| ≤
        A*Real.sqrt (r (u,v))*(|u|/|t|)^d+2*B*|u|^δ*(t-u)^(-(1:ℝ)/2) := by
    have hq := hsegV t ⟨ht.1.le,ht.2.le⟩
    have hrq : 0 < r (u,t) := lt_of_lt_of_le (by linarith only [ht.1]) (hgap _ hq)
    have hcomm := partialUV_comm_withinAt hD hq
      (((hr _ hq).sqrt hrq.ne').mul (hf _ hq)) (hpi t ht)
    change partialU D (partialV D w) (u,t) = partialV D (partialU D w) (u,t) at hcomm
    rw [← hcomm]
    have hfirst : A*Real.sqrt (r (u,t))*(|u|/|t|)^d ≤
        A*Real.sqrt (r (u,v))*(|u|/|t|)^d := by
      gcongr
      exact hrmaxV t ⟨ht.1.le,ht.2.le⟩
    have hinv := inverse_sqrt_radius_bound (sub_pos.mpr ht.1) (hgap _ hq)
    have hsecond : B*|u|^δ/Real.sqrt (r (u,t)) ≤
        2*B*|u|^δ*(t-u)^(-(1:ℝ)/2) := by
      have h := mul_le_mul_of_nonneg_left hinv (show 0 ≤ B*|u|^δ by positivity)
      convert h using 1 <;> ring
    exact (hw _ hq ht.1).trans (add_le_add hfirst hsecond)
  have hVb (s : ℝ) (ht : s ∈ Ioo u b) :
      |partialU D (partialV D w) (s,v)| ≤
        A*Real.sqrt (r (u,v))*(|u|/|v|)^d+2*B*|u|^δ*(v-s)^(-(1:ℝ)/2) := by
    have hs : s < v := ht.2.trans_le hbv
    have hq := hsegU s ⟨ht.1.le,ht.2.le⟩
    have hsu : |s| ≤ |u| := by
      rw [abs_of_neg (hs.trans hvb),abs_of_neg hu]
      exact neg_le_neg ht.1.le
    have hpw := Real.rpow_le_rpow (abs_nonneg _) hsu hδ
    have hrat := Real.rpow_le_rpow (show 0 ≤ |s|/|v| by positivity)
      (div_le_div_of_nonneg_right hsu (abs_nonneg v)) hd.1
    have hfirst : A*Real.sqrt (r (s,v))*(|s|/|v|)^d ≤
        A*Real.sqrt (r (u,v))*(|u|/|v|)^d := by
      gcongr
      exact hrmaxU s ⟨ht.1.le,ht.2.le⟩
    have hinv := inverse_sqrt_radius_bound (sub_pos.mpr hs) (hgap _ hq)
    have hsecond : B*|s|^δ/Real.sqrt (r (s,v)) ≤
        2*B*|u|^δ*(v-s)^(-(1:ℝ)/2) := by
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hpw hB) hinv
        (by positivity) (show 0 ≤ B*|u|^δ by positivity)
      convert h using 1 <;> ring
    exact (hw _ hq hs).trans (add_le_add hfirst hsecond)
  have hr1 : ContDiffOn ℝ 1 r D := hr.of_le (by norm_num)
  have hf1 : ContDiffOn ℝ 1 f D := hf.of_le (by norm_num)
  have expU (q : ℝ × ℝ) (hq : q ∈ D) := sqrtProduct_partialU hD hr1 hf1 hq (hzero q hq)
  have expV (q : ℝ × ℝ) (hq : q ∈ D) := sqrtProduct_partialV hD hr1 hf1 hq (hzero q hq)
  have hcu : ContinuousOn (fun t => partialU D w (u,t)) (Icc u v) := by
    apply ContinuousOn.congr
      (sqrtProduct_expr_continuousOn
        (hr.continuousOn.comp (by fun_prop) hsegV)
        (hf.continuousOn.comp (by fun_prop) hsegV)
        ((contDiffOn_partialU (n := 1) hr hD).continuousOn.comp (by fun_prop) hsegV)
        ((contDiffOn_partialU (n := 1) hf hD).continuousOn.comp (by fun_prop) hsegV)
        (show 0 ≤ 2*E*|u|^δ by positivity) (by norm_num : (0:ℝ) ≤ 3/4)
        (fun t ht => hr0 _ (hsegV t ht))
        (fun t ht => (hf0 _ (hsegV t ht)).trans_eq (by dsimp; ring))
        (fun t ht => hru _ (hsegV t ht)))
    intro t ht
    exact expU _ (hsegV t ht)
  have hcv : ContinuousOn (fun s => partialV D w (s,v)) (Icc u b) := by
    apply ContinuousOn.congr
      (sqrtProduct_expr_continuousOn
        (hr.continuousOn.comp (by fun_prop) hsegU)
        (hf.continuousOn.comp (by fun_prop) hsegU)
        ((contDiffOn_partialV (n := 1) hr hD).continuousOn.comp (by fun_prop) hsegU)
        ((contDiffOn_partialV (n := 1) hf hD).continuousOn.comp (by fun_prop) hsegU)
        (show 0 ≤ 2*E*|u|^δ by positivity) (by norm_num : (0:ℝ) ≤ 3/4)
        (fun s ht => hr0 _ (hsegU s ht)) ?_ (fun s ht => hrv _ (hsegU s ht)))
    · intro s ht
      exact expV _ (hsegU s ht)
    · intro s ht
      have hsu : |s| ≤ |u| := by
        rw [abs_of_neg (ht.2.trans_lt (hbv.trans_lt hvb)),abs_of_neg hu]
        exact neg_le_neg ht.1
      have hm := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hsu hδ)
        (mul_nonneg (by positivity : 0 ≤ 2*E) (hr0 _ (hsegU s ht)))
      exact (hf0 _ (hsegU s ht)).trans (hm.trans_eq (by change _ = 2*E*|u|^δ*r (s,v); ring))
  have hz : partialU D w (u,u) = 0 := by
    rw [show partialU D w (u,u) = _ from expU _ (hsegV u ⟨le_rfl,huv.le⟩),hcenter]
    simp
  have hdU (t : ℝ) (ht : t ∈ Ioo u v) : DifferentiableWithinAt ℝ (partialU D w) D (u,t) := by
    have hq := hsegV t ⟨ht.1.le,ht.2.le⟩
    exact (sqrtProduct_partials_differentiable hD hr hf hq
      (lt_of_lt_of_le (by linarith only [ht.1]) (hgap _ hq))).1
  have hdV (s : ℝ) (ht : s ∈ Ioo u b) : DifferentiableWithinAt ℝ (partialV D w) D (s,v) := by
    have hq := hsegU s ⟨ht.1.le,ht.2.le⟩
    exact (sqrtProduct_partials_differentiable hD hr hf hq
      (lt_of_lt_of_le (by linarith only [ht.2,hbv]) (hgap _ hq))).2
  have hIu := outgoing_weighted_kernel_integral huv.le hvb hR.le hA hB
    (show 0 ≤ |u|^δ by positivity) hd.2 h4
  have hIv := incoming_weighted_kernel_integral huv.le hvb hR.le hA hB
    (show 0 ≤ |u|^δ by positivity) (show 0 ≤ (|u|/|v|)^d by positivity) h4
  have hIv' := hIv.1.mono_set (by rw [uIcc_of_le hub,uIcc_of_le huv.le]; exact Icc_subset_Icc_right hbv)
  have hint := intervalIntegral.integral_mono_interval
    (a := u) (b := b) (c := u) (d := v) (le_refl u) hub hbv
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := u) (b := v))] with s hs
      change 0 ≤ A*Real.sqrt (r (u,v))*(|u|/|v|)^d+2*B*|u|^δ*(v-s)^(-(1:ℝ)/2)
      exact add_nonneg (by positivity)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))) hIv.1
  have hUw := outgoing_null_majorant huv.le hcu hsegV hdU hUb hIu.1
  rw [hz,sub_zero] at hUw
  have hder (s : ℝ) (hs : s ∈ Ioo u b) :
      HasDerivAt (fun t => partialV D w (t,v)) (partialU D (partialV D w) (s,v)) s := by
    have hl : HasDerivWithinAt (fun t : ℝ => (t,v)) ((1:ℝ),0) (Icc u b) s :=
      (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ v)
    exact ((hdV s hs).hasFDerivWithinAt.comp_hasDerivWithinAt s hl hsegU).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
  have hVw : |partialV D w (u,v)-partialV D w (b,v)| ≤
      ∫ s in u..b, (A*Real.sqrt (r (u,v))*(|u|/|v|)^d+2*B*|u|^δ*(v-s)^(-(1:ℝ)/2)) := by
    have hh := norm_sub_le_integral_of_norm_deriv_le_of_le hub hcv
      (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
      (ae_of_all _ fun s hs => by rw [(hder s hs).deriv, Real.norm_eq_abs]; exact hVb s hs)
      hIv'
    simpa only [Real.norm_eq_abs,abs_sub_comm] using hh
  have hUw' := hUw.trans hIu.2
  have hVw' := (abs_sub_le _ _ (0 : ℝ)).trans
    (add_le_add (hVw.trans (hint.trans hIv.2)) (by simpa only [sub_zero] using hbd))
  simp only [sub_zero] at hVw'
  have hS := Real.sqrt_pos.mpr hR
  have hsq := Real.sq_sqrt hR.le
  constructor
  · have h := weighted_to_scalar_bound (V := A/(1-d)*|u|+8*B*|u|^δ)
      hS hsq hE (by positivity) (hru _ hp) (hf0 _ hp)
      (expU _ hp) (hUw'.trans_eq (by ring))
    convert h using 1 <;> ring
  · have h := weighted_to_scalar_bound (V := A*(|u|/|v|)^d*|u|+8*B*|u|^δ+J)
      hS hsq hE (by positivity) (hrv _ hp) (hf0 _ hp)
      (expV _ hp) (hVw'.trans_eq (by ring))
    convert h using 1 <;> ring

end CriticalCollapse.Prio7
