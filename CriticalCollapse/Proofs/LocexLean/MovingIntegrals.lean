module

public import CriticalCollapse.Proofs.LocexLean.Trapezoid

@[expose] public section

namespace CriticalCollapse.LocexLean

open Set MeasureTheory

/-- Moving-time-interval bulk integral,.
This real-valued version is used only on a positive-radius cutoff. -/
noncomputable def cutoffBulk (f : ℝ × ℝ → ℝ) (u v ε s : ℝ) : ℝ :=
  ∫ ρ in ε..s, ∫ t in (u+ρ)..(v-ρ), f (ρ,t)

/-- Graph node LOCEX-E: a continuous integrand
on a cutoff trapezoid gives a continuous moving-slice integral. A continuous extension
of its pullback is derived by Tietze; no global regularity is assumed. -/
theorem locexE_moving_integral_continuous {K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u v ε s : ℝ}
    (hm : MapsTo (trapezoidMap u v) (Icc ε s ×ˢ Icc (0 : ℝ) 1) K)
    (hf : ContinuousOn f K) :
    ContinuousOn (fun ρ => ∫ t in (u+ρ)..(v-ρ), f (ρ,t)) (Icc ε s) := by
  let R := Icc ε s ×ˢ Icc (0 : ℝ) 1
  let g : ℝ × ℝ → ℝ := fun q => (v-u-2*q.1)*f (trapezoidMap u v q)
  have hmap : ContinuousOn (trapezoidMap u v) R := by unfold trapezoidMap; fun_prop
  have hg : ContinuousOn g R :=
    (by fun_prop : ContinuousOn (fun q : ℝ × ℝ => v-u-2*q.1) R).mul (hf.comp hmap hm)
  let gR : C(R,ℝ) := ⟨fun q => g q,continuousOn_iff_continuous_domRestrict.mp hg⟩
  obtain ⟨G,hG⟩ := gR.exists_restrict_eq (isClosed_Icc.prod isClosed_Icc)
  have hEq : ∀ q ∈ R, G q = g q := by
    intro q hq
    exact congrArg (fun h : C(R,ℝ) => h ⟨q,hq⟩) hG
  have hc : Continuous (fun ρ : ℝ => ∫ x in (0 : ℝ)..1, G (ρ,x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ x => G (ρ,x)) (by simpa only [Function.uncurry_def,Prod.mk.eta] using G.continuous) 0 1
  apply hc.continuousOn.congr
  intro ρ hρ
  dsimp only
  rw [← locexE_slice_substitution f u v ρ]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le zero_le_one] at hx
  exact (hEq (ρ,x) ⟨hρ,hx⟩).symm

/-- Graph node LOCEX-E: continuous cutoff bulk
integrals respect a pointwise inequality, including the possibly collapsed top slice. -/
theorem locexE_cutoffBulk_mono {K : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {u v ε s : ℝ} (hεs : ε ≤ s) (hs : s ≤ (v-u)/2)
    (hm : MapsTo (trapezoidMap u v) (Icc ε s ×ˢ Icc (0 : ℝ) 1) K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) (hle : ∀ q ∈ K, f q ≤ g q) :
    cutoffBulk f u v ε s ≤ cutoffBulk g u v ε s := by
  have hfc' : ContinuousOn (fun ρ => ∫ t in (u+ρ)..(v-ρ), f (ρ,t)) (uIcc ε s) := by
    rw [uIcc_of_le hεs]
    exact locexE_moving_integral_continuous hm hf
  have hgc' : ContinuousOn (fun ρ => ∫ t in (u+ρ)..(v-ρ), g (ρ,t)) (uIcc ε s) := by
    rw [uIcc_of_le hεs]
    exact locexE_moving_integral_continuous hm hg
  have hfi := hfc'.intervalIntegrable (μ := volume)
  have hgi := hgc'.intervalIntegrable (μ := volume)
  unfold cutoffBulk
  apply intervalIntegral.integral_mono_on hεs hfi hgi
  intro ρ hρ
  rw [← locexE_slice_substitution f u v ρ,← locexE_slice_substitution g u v ρ]
  have hw : 0 ≤ v-u-2*ρ := by linarith [hρ.2]
  have hfc : ContinuousOn (fun x => (v-u-2*ρ)*f (trapezoidMap u v (ρ,x))) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hf.comp
      (by unfold trapezoidMap; fun_prop : ContinuousOn (fun x => trapezoidMap u v (ρ,x)) (Icc (0 : ℝ) 1))
      (fun x hx => hm ⟨hρ,hx⟩))
  have hgc : ContinuousOn (fun x => (v-u-2*ρ)*g (trapezoidMap u v (ρ,x))) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hg.comp
      (by unfold trapezoidMap; fun_prop : ContinuousOn (fun x => trapezoidMap u v (ρ,x)) (Icc (0 : ℝ) 1))
      (fun x hx => hm ⟨hρ,hx⟩))
  have hfci : IntervalIntegrable (fun x => (v-u-2*ρ)*f (trapezoidMap u v (ρ,x))) volume 0 1 :=
    hfc.intervalIntegrable_of_Icc zero_le_one
  have hgci : IntervalIntegrable (fun x => (v-u-2*ρ)*g (trapezoidMap u v (ρ,x))) volume 0 1 :=
    hgc.intervalIntegrable_of_Icc zero_le_one
  apply intervalIntegral.integral_mono_on zero_le_one hfci hgci
  intro x hx
  exact mul_le_mul_of_nonneg_left (hle _ (hm ⟨hρ,hx⟩)) hw


/-- Graph node LOCEX-E: the real cutoff bulk
integral is additive for continuous integrands, with all integrability derived. -/
theorem locexE_cutoffBulk_add {K : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    {u v ε s : ℝ} (hεs : ε ≤ s)
    (hm : MapsTo (trapezoidMap u v) (Icc ε s ×ˢ Icc (0 : ℝ) 1) K)
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    cutoffBulk (fun q => f q+g q) u v ε s = cutoffBulk f u v ε s+cutoffBulk g u v ε s := by
  have hfi := (locexE_moving_integral_continuous hm hf).intervalIntegrable_of_Icc
    (μ := volume) hεs
  have hgi := (locexE_moving_integral_continuous hm hg).intervalIntegrable_of_Icc
    (μ := volume) hεs
  unfold cutoffBulk
  rw [← intervalIntegral.integral_add hfi hgi]
  apply intervalIntegral.integral_congr
  intro ρ hρ
  rw [uIcc_of_le hεs] at hρ
  dsimp only
  rw [← locexE_slice_substitution (fun q => f q+g q) u v ρ,
    ← locexE_slice_substitution f u v ρ,← locexE_slice_substitution g u v ρ]
  have hfc : ContinuousOn (fun x => (v-u-2*ρ)*f (trapezoidMap u v (ρ,x))) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hf.comp
      (by unfold trapezoidMap; fun_prop : ContinuousOn (fun x => trapezoidMap u v (ρ,x)) (Icc (0 : ℝ) 1))
      (fun x hx => hm ⟨hρ,hx⟩))
  have hgc : ContinuousOn (fun x => (v-u-2*ρ)*g (trapezoidMap u v (ρ,x))) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hg.comp
      (by unfold trapezoidMap; fun_prop : ContinuousOn (fun x => trapezoidMap u v (ρ,x)) (Icc (0 : ℝ) 1))
      (fun x hx => hm ⟨hρ,hx⟩))
  rw [← intervalIntegral.integral_add (hfc.intervalIntegrable_of_Icc zero_le_one)
    (hgc.intervalIntegrable_of_Icc zero_le_one)]
  apply intervalIntegral.integral_congr
  intro x _
  ring

end CriticalCollapse.LocexLean
