module

public import CriticalCollapse.Proofs.Ria279.C3PhiBoundarySix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull CentreExt LocRi191 Rij276

/-- Graph node RIB-C3PHI, centre limit in 2.5.1 (RI-GAPS-B L309–313):
under only C3 scalar/radius regularity and the proved cubic cancellations,
the actual third weighted derivative is continuous up to Gamma and
vanishes there. The compact constant is qualitative and local. -/
theorem ribC3phi_weightedThird_continuous6 {D : Set (ℝ × ℝ)} {u v A : ℝ}
    (huv : u < v) {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hf : ContDiffOn ℝ 3 f D)
    (hsub : centreTriangle u v ⊆ D) (hA : 0 ≤ A)
    (hr0 : ∀ q ∈ centreTriangle u v, 0 ≤ r q)
    (hb : ∀ q ∈ centreTriangle u v, |f q| ≤ A*(r q)^3 ∧
      |partialV D f q| ≤ A*(r q)^2 ∧ |partialV D (partialV D f) q| ≤ A*r q) :
    let g := partialV D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q)))
    ContinuousOn g (centreTriangle u v) ∧
      ∀ q ∈ centreTriangle u v, r q = 0 → g q = 0 := by
  intro g
  have hrv := contDiffOn_partialV (n := 2) hr hD
  have hrvv := contDiffOn_partialV (n := 1) hrv hD
  have hrvvv := contDiffOn_partialV (n := 0) hrvv hD
  have hfv := contDiffOn_partialV (n := 2) hf hD
  have hfvv := contDiffOn_partialV (n := 1) hfv hD
  have hfvvv := contDiffOn_partialV (n := 0) hfvv hD
  let K := fun q => |r q|+|partialV D r q|+|partialV D (partialV D r) q|+
    |partialV D (partialV D (partialV D r)) q|+|partialV D (partialV D (partialV D f)) q|
  have cK : ContinuousOn K (centreTriangle u v) :=
    (((((hr.continuousOn.mono hsub).abs.add (hrv.continuousOn.mono hsub).abs).add
      (hrvv.continuousOn.mono hsub).abs).add (hrvvv.continuousOn.mono hsub).abs).add
      (hfvvv.continuousOn.mono hsub).abs)
  obtain ⟨M,hM⟩ := (riaIe_triangle_compact u v).exists_bound_of_continuousOn cK
  let B := |M|+1
  let AA := A+B
  let C := AA*(1+2*B+3*B^2+3*B^3)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hAA : 0 ≤ AA := add_nonneg hA hB
  have hAB : A ≤ AA := le_add_of_nonneg_right hB
  have hBA : B ≤ AA := le_add_of_nonneg_left hA
  have hbounds (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) :
      r q ≤ B ∧ |partialV D r q| ≤ B ∧ |partialV D (partialV D r) q| ≤ B ∧
      |partialV D (partialV D (partialV D r)) q| ≤ B ∧
      |partialV D (partialV D (partialV D f)) q| ≤ B := by
    have hh := hM q hq
    rw [Real.norm_eq_abs] at hh
    have hh' : K q ≤ B := (le_abs_self _).trans (hh.trans (by dsimp only [B]; linarith only [le_abs_self M]))
    dsimp only [K] at hh'
    have h0 := abs_nonneg (r q)
    have h1 := abs_nonneg (partialV D r q)
    have h2 := abs_nonneg (partialV D (partialV D r) q)
    have h3 := abs_nonneg (partialV D (partialV D (partialV D r)) q)
    have h4 := abs_nonneg (partialV D (partialV D (partialV D f)) q)
    exact ⟨by linarith only [hh',h0,h1,h2,h3,h4,le_abs_self (r q)],
      by linarith only [hh',h0,h1,h2,h3,h4],by linarith only [hh',h0,h1,h2,h3,h4],
      by linarith only [hh',h0,h1,h2,h3,h4],by linarith only [hh',h0,h1,h2,h3,h4]⟩
  have hz (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) (hzq : r q = 0) : g q = 0 :=
    (ribC3phi_weightedThird_centre5 huv hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
      hsub hA hB hr0 (fun z hz => (hbounds z hz).1) (fun z hz => (hbounds z hz).2.1)
      (fun z hz => (hbounds z hz).2.2.1) hb hq hzq).2
  have hmajor (q : ℝ × ℝ) (hq : q ∈ centreTriangle u v) : |g q| ≤ C*Real.sqrt (r q) := by
    by_cases heq : r q = 0
    · rw [hz q hq heq,heq,Real.sqrt_zero]
      simp only [abs_zero,mul_zero,le_refl]
    · have hpos : 0 < r q := lt_of_le_of_ne (hr0 q hq) (Ne.symm heq)
      have hs : (Real.sqrt (r q))^2 = r q := Real.sq_sqrt (hr0 q hq)
      have hs4 : (Real.sqrt (r q))^4 = (r q)^2 := by rw [show (Real.sqrt (r q))^4 = ((Real.sqrt (r q))^2)^2 by ring,hs]
      have hs6 : (Real.sqrt (r q))^6 = (r q)^3 := by rw [show (Real.sqrt (r q))^6 = ((Real.sqrt (r q))^2)^3 by ring,hs]
      exact ribC3phi_weightedThird_cubic_bound6 (Real.sqrt_pos.mpr hpos) hAA hB
        (by simpa only [hs] using (hbounds q hq).1)
        (by rw [hs6]; exact (hb q hq).1.trans (mul_le_mul_of_nonneg_right hAB (by positivity)))
        (by rw [hs4]; exact (hb q hq).2.1.trans (mul_le_mul_of_nonneg_right hAB (by positivity)))
        (by rw [hs]; exact (hb q hq).2.2.trans (mul_le_mul_of_nonneg_right hAB (hr0 q hq)))
        ((hbounds q hq).2.2.2.2.trans hBA) (hbounds q hq).2.1 (hbounds q hq).2.2.1
        (hbounds q hq).2.2.2.1 (sqrtProduct_thirdV5 hD hr hf (hsub hq) hpos)
  refine ⟨?_,hz⟩
  intro q hq
  by_cases heq : r q = 0
  · have ht : Tendsto (fun z => C*Real.sqrt (r z)) (𝓝[centreTriangle u v] q) (𝓝 0) := by
      simpa only [heq,Real.sqrt_zero,mul_zero] using
        (((hr.continuousOn.mono hsub) q hq).sqrt.const_mul C).tendsto
    have hb' : ∀ᶠ z in 𝓝[centreTriangle u v] q, ‖g z‖ ≤ C*Real.sqrt (r z) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa only [Real.norm_eq_abs] using hmajor z hz
    change Tendsto g _ (𝓝 (g q))
    rw [hz q hq heq]
    exact squeeze_zero_norm' hb' ht
  · have hw : ContDiffWithinAt ℝ 3 (fun z => Real.sqrt (r z)*f z) D q :=
      ((hr q (hsub hq)).sqrt heq).mul (hf q (hsub hq))
    have hw1 : ContDiffWithinAt ℝ 2 (partialV D (fun z => Real.sqrt (r z)*f z)) D q :=
      hw.fderivWithin_right_apply contDiffWithinAt_const hD (by norm_num) (hsub hq)
    have hw2 : ContDiffWithinAt ℝ 1 (partialV D (partialV D (fun z => Real.sqrt (r z)*f z))) D q :=
      hw1.fderivWithin_right_apply contDiffWithinAt_const hD (by norm_num) (hsub hq)
    have hw3 : ContDiffWithinAt ℝ 0 g D q :=
      hw2.fderivWithin_right_apply contDiffWithinAt_const hD (by norm_num) (hsub hq)
    exact hw3.continuousWithinAt.mono hsub

end CriticalCollapse.Ria279
