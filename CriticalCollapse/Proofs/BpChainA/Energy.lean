module

public import CriticalCollapse.Proofs.BpChainA.BsSolution
public import CriticalCollapse.Proofs.BpChainA.BackgroundAlgebra
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology MeasureTheory Model2

/-- Graph node BP-BG#bg4-energy-bound, equation-based pointwise step
: the actual incoming mass equation and
the source BG2 comparison give the stated energy domination. -/
theorem bg4_pointwise_on_strip {Λ u0 v1 : ℝ} (hΛ : Λ < 0) (hu0 : u0 < 0) (hv1 : 0 < v1)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r φ)
    (hreg : ∀ p ∈ Ico u0 0 ×ˢ Icc 0 v1, 0 < partialV (Ico u0 0 ×ˢ Icc 0 v1) r p)
    (hin : ∀ u ∈ Ico u0 0, r (u, 0) = -u / 2)
    (hm0 : ∀ u ∈ Ico u0 0, 1 ≤ hawkingMass Λ (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (u, 0))
    {q : ℝ × ℝ} (hq : q ∈ Ico u0 0 ×ˢ Icc 0 v1)
    (hBG2 : renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r q ≤
      Real.exp (1 / 2) * renormLapse (Ico u0 0 ×ˢ Icc 0 v1) Ω2 r (q.1, 0)) :
    let D := Ico u0 0 ×ˢ Icc 0 v1
    |q.1| * (renormLapse D Ω2 r (q.1, 0))⁻¹ * (partialU D φ q) ^ 2 ≤
      -partialU D (hawkingMass Λ D Ω2 r) q := by
  let D := Ico u0 0 ×ˢ Icc 0 v1
  have hq0 : (q.1, (0 : ℝ)) ∈ D := ⟨hq.1, le_rfl, hv1.le⟩
  have hg0 : 0 < renormLapse D Ω2 r (q.1, 0) :=
    div_pos (hs.2.2.2.2.2.1 _ hq0) (hreg _ hq0)
  have hg : 0 < renormLapse D Ω2 r q := div_pos (hs.2.2.2.2.2.1 _ hq) (hreg _ hq)
  have hexp : Real.exp (1 / 2) ≤ 2 := by
    have hh := Real.exp_le_exp.mpr (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using hh
  have hcomp : renormLapse D Ω2 r q ≤ 2 * renormLapse D Ω2 r (q.1, 0) :=
    hBG2.trans (mul_le_mul_of_nonneg_right hexp hg0.le)
  have hmass : -partialU D (hawkingMass Λ D Ω2 r) q =
      4 * r q / renormLapse D Ω2 r q * partialU D φ q ^ 2 := by
    rw [(Ident.w2_massPropagation (solution_two_of_three hs) hq (strip_mem_closure_interior hu0 hv1 hq)).2]
    unfold renormLapse
    field_simp
    <;> ring
  exact bg4_pointwise hg0 hg (bs_strip_geometry hΛ hu0 hv1 hs hreg hin hm0 q hq).1 hcomp hmass

/-- Graph node BP-BG#bg4-energy-bound, improper indicator integration
: nonnegative energy dominated by the
incoming mass drop on a measurable slice is integrable up to the missing
endpoint. This analysis helper proves the endpoint passage from the
actual differential domination and lower mass bound; no endpoint energy
bound or integrability hypothesis is added. -/
theorem bg4_indicator_integral {a B mLower : ℝ} {energy mass dmass : ℝ → ℝ}
    {S : Set ℝ} (ha : a < 0) (hS : MeasurableSet S)
    (he : ContinuousOn energy (Ico a 0)) (hm : ContinuousOn mass (Ico a 0))
    (hdm : ContinuousOn dmass (Ico a 0))
    (hd : ∀ t ∈ Ico a 0, HasDerivWithinAt mass (dmass t) (Ico a 0) t)
    (he0 : ∀ t ∈ Ico a 0, 0 ≤ energy t)
    (hdm0 : ∀ t ∈ Ico a 0, dmass t ≤ 0)
    (hdom : ∀ t ∈ Ico a 0, t ∈ S → energy t ≤ -dmass t)
    (hlow : ∀ t ∈ Ico a 0, mLower ≤ mass t) (hhigh : mass a ≤ mLower + B) :
    IntervalIntegrable (S.indicator energy) volume a 0 ∧
      (∫ t in a..0, S.indicator energy t) ≤ B := by
  let f := S.indicator energy
  have hf0 : ∀ t ∈ Ico a 0, 0 ≤ f t := by
    intro t ht
    by_cases htS : t ∈ S
    · simpa only [f, indicator_of_mem htS] using he0 t ht
    · simp only [f, indicator_of_notMem htS, le_refl]
  have hfdom : ∀ t ∈ Ico a 0, f t ≤ -dmass t := by
    intro t ht
    by_cases htS : t ∈ S
    · simpa only [f, indicator_of_mem htS] using hdom t ht htS
    · simpa only [f, indicator_of_notMem htS] using neg_nonneg.mpr (hdm0 t ht)
  have hfinite : ∀ b ∈ Ico a 0,
      IntegrableOn f (Icc a b) volume ∧ (∫ t in a..b, f t) ≤ B := by
    intro b hb
    have hsub : Icc a b ⊆ Ico a 0 := fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
    have hfI : IntegrableOn f (Icc a b) volume := (he.mono hsub).integrableOn_Icc.indicator hS
    refine ⟨hfI, ?_⟩
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1 (hm.mono hsub)
      (f' := dmass) (fun t ht => (hd t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
        (mem_of_superset (Ioo_mem_nhds ht.1 (ht.2.trans hb.2)) Ioo_subset_Ico_self))
      ((hdm.mono hsub).intervalIntegrable_of_Icc (μ := volume) hb.1)
    have hh := intervalIntegral.integral_mono_on hb.1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hb.1).mpr hfI)
      ((hdm.mono hsub).neg.intervalIntegrable_of_Icc (μ := volume) hb.1)
      (fun t ht => hfdom t (hsub ht))
    change (∫ t in a..b, f t) ≤ ∫ t in a..b, -dmass t at hh
    rw [intervalIntegral.integral_neg, hFTC] at hh
    linarith [hlow b hb]
  let bn := fun n : ℕ => a * (1 / ((n : ℝ) + 1))
  have hbn : ∀ n, bn n ∈ Ico a 0 := by
    intro n
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact ⟨by simpa only [mul_one] using mul_le_mul_of_nonpos_left hle ha.le,
      mul_neg_of_neg_of_pos ha hp⟩
  have hbLim : Tendsto bn atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul a
  have hfull : IntegrableOn f (Ioc a 0) volume := by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := B)
      (a := a) (b := bn) (fun n => (hfinite (bn n) (hbn n)).1.mono_set Ioc_subset_Icc_self) hbLim
    apply Eventually.of_forall
    intro n
    have heq : (∫ t in Ioc a (bn n), ‖f t‖) = ∫ t in a..bn n, f t := by
      rw [intervalIntegral.integral_of_le (hbn n).1]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact Real.norm_of_nonneg (hf0 t ⟨ht.1.le, ht.2.trans_lt (hbn n).2⟩)
    rw [heq]
    exact (hfinite (bn n) (hbn n)).2
  have hIcc : IntegrableOn f (Icc a 0) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioc (f := f) (μ := volume) (a := a) (b := 0)).mpr hfull
  have hprim : ContinuousOn (fun b => ∫ t in a..b, f t) (Icc a 0) := by
    have hh := intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn f (uIcc a 0) volume by simpa only [uIcc_of_le ha.le] using hIcc)
    simpa only [uIcc_of_le ha.le] using hh
  have hlimit : Tendsto (fun n => ∫ t in a..bn n, f t) atTop (𝓝 (∫ t in a..0, f t)) :=
    (hprim 0 ⟨ha.le, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hbLim, Eventually.of_forall (fun n => ⟨(hbn n).1, (hbn n).2.le⟩)⟩)
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hfull,
    le_of_tendsto' hlimit (fun n => (hfinite (bn n) (hbn n)).2)⟩

end CriticalCollapse.BpChainA
