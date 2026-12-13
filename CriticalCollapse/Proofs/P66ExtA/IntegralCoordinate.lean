module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import CriticalCollapse.Proofs.P66ExtA.RadialChart
public import CriticalCollapse.Proofs.P66ExtA.InverseJacobian

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Filter Topology

/-- Graph node P66-JAC (P66-CLOSE §2.2 Steps 5–6): construct the
coordinate from its positive C3 integrand on the entire closed interval,
including zero. Its actual inverse is C4, and its first derivative is
the reciprocal integrand; no chart or inverse equation is assumed. -/
theorem integralCoordinate_chart {a b : ℝ} (ha : a ≤ 0) (hb : 0 < b)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Icc a b))
    (hpos : ∀ v ∈ Icc a b, 0 < g v) :
    let I := Icc a b
    let F := fun v => ∫ t in (0 : ℝ)..v, g t
    let J := Icc (F a) (F b)
    let V := Function.invFunOn F I
    F 0 = 0 ∧ F a < F b ∧ F '' I = J ∧
      ContDiffOn ℝ 4 F I ∧ MapsTo V J I ∧
      LeftInvOn V F I ∧ RightInvOn V F J ∧ ContDiffOn ℝ 4 V J ∧
      (∀ v ∈ I, derivWithin F I v = g v) ∧
      (∀ w ∈ J, derivWithin V J w = (g (V w))⁻¹) := by
  classical
  let I := Icc a b
  let F := fun v => ∫ t in (0 : ℝ)..v, g t
  have hab : a < b := ha.trans_lt hb
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hd (v : ℝ) (hv : v ∈ I) : HasDerivWithinAt F (g v) I v := by
    have : Fact (v ∈ Icc a b) := ⟨hv⟩
    have hsub : uIcc 0 v ⊆ I := by
      apply uIcc_subset_Icc
      · exact ⟨ha, hb.le⟩
      · exact hv
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) (t := Icc a b)
      ((hg.continuousOn.mono hsub).intervalIntegrable)
      (hg.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc v)
      (hg.continuousOn v hv)
  have hF : ContDiffOn ℝ 4 F I := by
    rw [show (4 : WithTop ℕ∞) = 3+1 by norm_num, contDiffOn_succ_iff_derivWithin hI]
    refine ⟨fun v hv => (hd v hv).differentiableWithinAt, by simp, ?_⟩
    exact hg.congr (fun v hv => (hd v hv).derivWithin (hI v hv))
  have hFPos (v : ℝ) (hv : v ∈ I) : 0 < derivWithin F I v := by
    rw [(hd v hv).derivWithin (hI v hv)]
    exact hpos v hv
  obtain ⟨hFab,hImage,hMap,hLeft,hRight,hV⟩ := radialChart_interval hab hF hFPos
  let J := Icc (F a) (F b)
  let V := Function.invFunOn F I
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hFab
  dsimp only
  refine ⟨by simp,hFab,hImage,hF,hMap,hLeft,hRight,hV,?_,?_⟩
  · intro v hv
    exact (hd v hv).derivWithin (hI v hv)
  · intro w hw
    have hDV := (hV.differentiableOn (by norm_num) w hw).hasDerivWithinAt
    have hComp := (hd (V w) (hMap hw)).comp w hDV hMap
    have hId : HasDerivWithinAt (fun x : ℝ => x)
        (g (V w) * derivWithin V J w) J w := by
      exact hComp.congr_of_mem (fun z hz => (hRight hz).symm) hw
    have hEq : g (V w) * derivWithin V J w = 1 := by
      have he := hId.derivWithin (hJ w hw)
      rw [derivWithin_id' w J (hJ w hw)] at he
      exact he.symm
    apply (mul_left_cancel₀ (hpos (V w) (hMap hw)).ne')
    rw [hEq, mul_inv_cancel₀ (hpos (V w) (hMap hw)).ne']

/-- Graph node P66-JAC (P66-CLOSE §2.2 Step 6): integrate the forward
Jacobian bounds to bound the actual natural outgoing coordinate width. -/
theorem integralCoordinate_width {b κ : ℝ} (hb : 0 ≤ b) (_hκ : 0 < κ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 b))
    (hBounds : ∀ v ∈ Icc 0 b, κ⁻¹ ≤ g v ∧ g v ≤ κ) :
    κ⁻¹*b ≤ (∫ v in (0 : ℝ)..b, g v) ∧ (∫ v in (0 : ℝ)..b, g v) ≤ κ*b := by
  have hi : IntervalIntegrable g MeasureTheory.volume 0 b := hg.intervalIntegrable_of_Icc hb
  constructor
  · have h := intervalIntegral.integral_mono_on hb
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => κ⁻¹) MeasureTheory.volume 0 b)
      hi (fun v hv => (hBounds v hv).1)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h
  · have h := intervalIntegral.integral_mono_on hb hi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => κ) MeasureTheory.volume 0 b)
      (fun v hv => (hBounds v hv).2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] using h

/-- Graph node P66-JAC (P66-CLOSE §2.2 Steps 3–5): the actual integral
coordinate for a logarithmic integrand gives the first inverse equation
and both higher inverse identities. The logarithm is C3 on both sides
of zero with matched jets, as supplied by the background predecessor. -/
theorem integralCoordinate_logJacobian {a b : ℝ} (ha : a ≤ 0) (hb : 0 < b)
    {l : ℝ → ℝ} {s shift : ℝ} (hl : ContDiffOn ℝ 3 l (Icc a b)) :
    let I := Icc a b
    let F := fun v => ∫ t in (0 : ℝ)..v, Real.exp (-shift-s*l t)
    let J := Icc (F a) (F b)
    let V := Function.invFunOn F I
    ContDiffOn ℝ 4 F I ∧ ContDiffOn ℝ 4 V J ∧ MapsTo V J I ∧
      (∀ w ∈ J, derivWithin V J w = Real.exp (shift+s*l (V w))) ∧
      (∀ w ∈ J,
        iteratedDerivWithin 2 V J w = s*(derivWithin V J w)^2*derivWithin l I (V w) ∧
        iteratedDerivWithin 3 V J w = s*(derivWithin V J w)^3*
          (2*s*(derivWithin l I (V w))^2+iteratedDerivWithin 2 l I (V w))) := by
  have hg : ContDiffOn ℝ 3 (fun v => Real.exp (-shift-s*l v)) (Icc a b) :=
    (contDiffOn_const.sub (contDiffOn_const.mul hl)).exp
  obtain ⟨_,hFab,_,hF,hmap,_,_,hV,_,hFirst⟩ :=
    integralCoordinate_chart ha hb hg (fun _ _ => Real.exp_pos _)
  have hEq : ∀ w ∈ Icc
      (∫ t in (0 : ℝ)..a, Real.exp (-shift-s*l t))
      (∫ t in (0 : ℝ)..b, Real.exp (-shift-s*l t)),
      derivWithin (Function.invFunOn (fun v => ∫ t in (0 : ℝ)..v, Real.exp (-shift-s*l t)) (Icc a b))
        (Icc (∫ t in (0 : ℝ)..a, Real.exp (-shift-s*l t))
          (∫ t in (0 : ℝ)..b, Real.exp (-shift-s*l t))) w =
      Real.exp (shift+s*l (Function.invFunOn (fun v => ∫ t in (0 : ℝ)..v,
        Real.exp (-shift-s*l t)) (Icc a b) w)) := by
    intro w hw
    rw [hFirst w hw, ← Real.exp_neg]
    congr 1
    ring
  exact ⟨hF,hV,hmap,hEq,
    inverseJacobian_secondThird (uniqueDiffOn_Icc hFab) (uniqueDiffOn_Icc (ha.trans_lt hb))
      (hV.of_le (by norm_num)) (hl.of_le (by norm_num)) hmap hEq⟩

end CriticalCollapse.P66ExtA
