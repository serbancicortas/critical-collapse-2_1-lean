module

public import CriticalCollapse.Proofs.BpChainB.FieldCalculus
public import CriticalCollapse.Proofs.BpChainA.Transport

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Model2

/-- BP-PERT#improve-A0-A2-A1,: the actual
radius is between |u|/2 and |u|, by integrating the bootstrap outgoing bound.
The numerical condition is precisely the source S2 after blueshift decay. -/
theorem bpPert_radius_bounds {L u v b : ℝ} {D : Set (ℝ × ℝ)}
    {O r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r φ)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hnorm : r (u,0) = |u|/2)
    (hdv : ∀ t ∈ Icc 0 v, 0 ≤ partialV D r (u,t) ∧ partialV D r (u,t) ≤ 10*Real.exp (-b))
    (hS2 : 20*v*Real.exp (-b) ≤ |u|) :
    |u|/2 ≤ r (u,v) ∧ r (u,v) ≤ |u| := by
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hc := (DoubleNull.contDiffOn_partialV (n := 0) hr1 hs.2.1).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hseg
  have hFTC := Energy2.integral_partialV_segment hs.2.1 hr1 (a := 0) (b := v) (u := u)
    (by simpa only [uIcc_of_le hv] using hseg)
  have hnonneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hv
    (fun t ht => (hdv t ht).1)
  have hupper := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hv
    (hc.intervalIntegrable_of_Icc hv) intervalIntegrable_const (fun t ht => (hdv t ht).2)
  simp only [Function.comp_apply,id_eq] at hupper
  rw [hFTC,hnorm] at hupper hnonneg
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hupper
  constructor <;> nlinarith

/-- BP-PERT#improve-A0-A2-A1, L.666: S2 at |u0| and the source
blueshift decay imply the pointwise numerical condition used above. -/
theorem bpPert_radius_S2 {u u0 v b : ℝ} (hu0 : u0 < 0) (hu : u ∈ Ico u0 0)
    (hv : 0 ≤ v) (hdecay : Real.exp (-b) ≤ (u/u0)^2)
    (hS2 : 20*v*|u0| ≤ u0^2) : 20*v*Real.exp (-b) ≤ |u| := by
  have hU : 0 < |u0| := abs_pos.mpr hu0.ne
  have hsmall : 20*v ≤ |u0| := by rw [← sq_abs] at hS2; nlinarith
  have hcompare : (u/u0)^2 ≤ |u|/|u0| := by
    have hle : |u| ≤ |u0| := by rw [abs_of_neg hu.2,abs_of_neg hu0]; linarith [hu.1]
    rw [div_pow,← sq_abs u,← sq_abs u0]
    apply (div_le_div_iff₀ (sq_pos_of_pos hU) hU).mpr
    nlinarith [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hle)]
  calc
    _ ≤ 20*v*(|u|/|u0|) := mul_le_mul_of_nonneg_left (hdecay.trans hcompare) (by positivity)
    _ ≤ |u0| *(|u|/|u0|) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by field_simp

/-- BP-PERT#improve-A0-A2-A1, lapse lower bound (L.666): positivity
of the actual theta energy gives gamma(u,0)<=gamma(u,v) by Ray-v. -/
theorem bpPert_gamma_lower {L u v : ℝ} {D : Set (ℝ × ℝ)}
    {O r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r φ)
    (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hr : ∀ t ∈ Icc 0 v, 0 < r (u,t))
    (hdv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t)) :
    renormLapse D O r (u,0) ≤ renormLapse D O r (u,v) := by
  have hi := BpChainB.logGamma_primitive hs hv hseg hr hdv
  have hnonneg : 0 ≤ Real.log (renormLapse D O r (u,v)) - Real.log (renormLapse D O r (u,0)) := by
    rw [hi]
    exact intervalIntegral.integral_nonneg hv (fun t ht => mul_nonneg (sq_nonneg _) (hdv t ht).le)
  have hg0 : 0 < renormLapse D O r (u,0) :=
    div_pos (hs.2.2.2.2.2.1 _ (hseg 0 ⟨le_rfl,hv⟩)) (hdv 0 ⟨le_rfl,hv⟩)
  have hgv : 0 < renormLapse D O r (u,v) :=
    div_pos (hs.2.2.2.2.2.1 _ (hseg v ⟨hv,le_rfl⟩)) (hdv v ⟨hv,le_rfl⟩)
  exact (Real.log_le_log_iff hg0 hgv).mp (by linarith)

/-- BP-PERT#improve-A0-A2-A1, L.666: A2 and S3 improve the lapse
upper bound from the actual bootstrap difference, with constant two. -/
theorem bpPert_gamma_upper {g g0 eb v U A : ℝ}
    (hg0 : 0 < g0) (heb : 0 ≤ eb) (hv : 0 ≤ v) (hU : 0 ≤ U)
    (hbg : eb*g0 ≤ 2*A)
    (hA2 : |g-g0| ≤ 100*eb*v^(1/4 : ℝ)*U*g0^2)
    (hS3 : 200*v^(1/4 : ℝ)*U*A ≤ 1) : g ≤ 2*g0 := by
  have hbound := mul_le_mul_of_nonneg_left hbg
    (show 0 ≤ 100*v^(1/4 : ℝ)*U*g0 by positivity)
  have hsmall := mul_le_mul_of_nonneg_right hS3 hg0.le
  have hdiff := (abs_le.mp hA2).2
  nlinarith

/-- BP-INST#eta-delta-estimates,, geometric
closure input: every point of a contained nondegenerate closed rectangle
lies in the closure of the interior of the actual solution domain. -/
theorem rectangle_mem_closure_interior {D : Set (ℝ × ℝ)} {a b v : ℝ}
    (hab : a < b) (hv : 0 < v) (hrect : Icc a b ×ˢ Icc 0 v ⊆ D)
    {q : ℝ × ℝ} (hq : q ∈ Icc a b ×ˢ Icc 0 v) : q ∈ closure (interior D) := by
  have hq' : q ∈ closure (interior (Icc a b ×ˢ Icc 0 v)) := by
    rwa [interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
      closure_Ioo hab.ne,closure_Ioo hv.ne]
  exact closure_mono (interior_mono hrect) hq'

/-- BP-PERT#improve-A0-A2-A1,: the incoming
radius derivative stays at most -1/2 by integrating the actual wave-radius
identity; this also supplies the sign in the eta/delta mass identity. -/
theorem bpPert_du_negative {L u v : ℝ} {D : Set (ℝ × ℝ)}
    {O r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 (-L) D O r φ)
    (hL : 0 ≤ L) (hv : 0 ≤ v) (hseg : ∀ t ∈ Icc 0 v, (u,t) ∈ D)
    (hpi : ∀ t ∈ Icc 0 v, (u,t) ∈ closure (interior D))
    (hr : ∀ t ∈ Icc 0 v, 0 ≤ r (u,t))
    (hdv : ∀ t ∈ Icc 0 v, 0 < partialV D r (u,t))
    (hnorm : partialU D r (u,0) = -1/2) : partialU D r (u,v) ≤ -1/2 := by
  have hi := BpChainB.duRadius_primitive hs hv hseg hpi (fun t ht => (hdv t ht).ne')
  have hnonpos : (∫ t in (0 : ℝ)..v,
      -(L/2)*r (u,t)*renormLapse D O r (u,t)*partialV D r (u,t)) ≤ 0 := by
    rw [← neg_nonneg]
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hv
    intro t ht
    apply neg_nonneg.mpr
    have hgamma : 0 < renormLapse D O r (u,t) :=
      div_pos (hs.2.2.2.2.2.1 _ (hseg t ht)) (hdv t ht)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hr t ht)) hgamma.le) (hdv t ht).le
  rw [hnorm] at hi
  linarith

end CriticalCollapse.BpChainC
