module

public import CriticalCollapse.Proofs.B0ChainA.In41Smooth
public import CriticalCollapse.Proofs.RiiOwnerB.SourceScalarEnergy
public import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarClosedSource

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 Elem
open scoped ContDiff

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.284): a finite
characteristic prefix has oscillation at most half its energy plus length.
The endpoint at V=0 is not used in the fundamental theorem of calculus. -/
theorem h1_prefix_oscillation {a b E M : ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (hlen : b-a ≤ M)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ V ∈ Ioo a b, HasDerivAt f (g V) V)
    (he : (∫ V in a..b, g V^2) ≤ E) :
    |f b-f a| ≤ (E+M)/2 := by
  have hi : IntervalIntegrable g MeasureTheory.volume a b := hg.intervalIntegrable_of_Icc hab.le
  have hi2 : IntervalIntegrable (fun V => g V^2) MeasureTheory.volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hf hd hi
  have hn := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (f := g) hab.le
  have hib : IntervalIntegrable (fun V => (g V^2+1)/2) MeasureTheory.volume a b :=
    (((hg.pow 2).add continuousOn_const).div_const 2).intervalIntegrable_of_Icc hab.le
  have hle : (∫ V in a..b, |g V|) ≤ ∫ V in a..b, (g V^2+1)/2 := by
    apply intervalIntegral.integral_mono_on hab.le hi.abs hib
    intro V _
    nlinarith [sq_nonneg (|g V|-1),sq_abs (g V)]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add hi2 intervalIntegrable_const,
    intervalIntegral.integral_const] at hle
  simp only [smul_eq_mul,mul_one] at hle
  rw [Real.norm_eq_abs,hftc] at hn
  simp only [Real.norm_eq_abs] at hn
  linarith

/-- Graph node B0-HYP51#h1-threshold (BRANCH-ZERO L.140,L.284): the
full source matching datum gives a uniform logarithmic scalar error on C.
The curve gap bounds the logarithm and the positive remainder exponent. -/
theorem h1_curve_profile {n : ℕ} (hn : 4 ≤ n) {Λ uIn A : ℝ}
    (hA : 0 < A) {Ω r φ : ℝ × ℝ → ℝ}
    (hcdata : HasCurveCData (b0c n) Λ uIn (CriticalCollapse.regionI (b0c n) Λ uIn) A Ω r φ)
    (hgap : ∀ u ∈ Ico uIn 0, u < vCurve (b0c n) Λ u)
    (hΛ : Λ < 0) (hu : uIn ∈ Ico (-1 : ℝ) 0) :
    ∀ u ∈ Ico uIn 0,
      |φ (u,vCurve (b0c n) Λ u)+b0c n*Real.log (-u)| ≤
        A+2*b0c n*Real.log 2 := by
  intro u hU
  have hc := b0Par_c_pos n hn
  have hq := sq_pos_of_pos hc
  have hβ := (b0Par_two_sub_alpha n hn).2.1
  have hα : 0 ≤ alphaC (b0c n) := by unfold alphaC; positivity
  have hex : 0 ≤ 2-alphaC (b0c n)+alphaC (b0c n)/(2*b0c n^2) := by
    change 0 ≤ 2-b0alpha n+b0alpha n/(2*b0c n^2)
    positivity
  have hX1 : |u| ≤ 1 := by rw [abs_of_neg hU.2]; linarith [hu.1,hU.1]
  have hrem := (hcdata (u,vCurve (b0c n) Λ u)
    (Riid288.mem_curveC_iff_vCurve.mpr ⟨hU,rfl⟩)).1
  have hp := Real.rpow_le_one (abs_nonneg u) hX1 hex
  have hremA : |φ (u,vCurve (b0c n) Λ u)-
      (-b0c n*Real.log (-u)-2*b0c n*Real.log (1/2*(1+Real.sqrt (vCurve (b0c n) Λ u/u))))| ≤ A :=
    hrem.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hA.le)
  have hv : vCurve (b0c n) Λ u < 0 := by
    rw [← hyp51_frozen_curve hn]
    exact b0vC_neg n hΛ hU.2
  have hx0 : 0 ≤ vCurve (b0c n) Λ u/u := div_nonneg_of_nonpos hv.le hU.2.le
  have hx1 : vCurve (b0c n) Λ u/u ≤ 1 := (div_le_one_of_neg hU.2).mpr (hgap u hU).le
  have hs0 := Real.sqrt_nonneg (vCurve (b0c n) Λ u/u)
  have hs1 : Real.sqrt (vCurve (b0c n) Λ u/u) ≤ 1 :=
    (Real.sqrt_le_one).mpr hx1
  let t := (1/2:ℝ)*(1+Real.sqrt (vCurve (b0c n) Λ u/u))
  have ht0 : 0 < t := by dsimp only [t]; linarith
  have htlo : (1/2:ℝ) ≤ t := by dsimp only [t]; linarith
  have hthi : t ≤ 1 := by dsimp only [t]; linarith
  have hlog0 : Real.log t ≤ 0 := Real.log_nonpos ht0.le hthi
  have hloglo : -Real.log 2 ≤ Real.log t := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) htlo
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,Real.log_inv] at hh
    exact hh
  have hlog : |Real.log t| ≤ Real.log 2 := by rw [abs_of_nonpos hlog0]; linarith
  have he : φ (u,vCurve (b0c n) Λ u)+b0c n*Real.log (-u) =
      (φ (u,vCurve (b0c n) Λ u)-(-b0c n*Real.log (-u)-2*b0c n*Real.log t))-
        2*b0c n*Real.log t := by ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add hremA ?_)
  rw [abs_mul,abs_of_pos (show 0 < 2*b0c n by positivity)]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

end CriticalCollapse.B0ChainA
