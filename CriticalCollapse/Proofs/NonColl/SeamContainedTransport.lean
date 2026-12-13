module

public import CriticalCollapse.Proofs.Ode4.BN08Commuted
public import CriticalCollapse.Proofs.CovRootA.Jets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory
open scoped Interval Topology

private theorem transverse_derivative_interior
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {s v : ℝ}
    (hD : UniqueDiffOn ℝ D) (hp : (s,v) ∈ interior D) (j : ℕ)
    (hf : ContDiffOn ℝ (j + 2 : ℕ) f D)
    (hM : ContDiffOn ℝ (j + 1 : ℕ) (partialU D (partialV D f)) D) :
    HasDerivAt (fun t => (partialV D)^[j + 2] f (t,v))
      ((partialV D)^[j + 1] (partialU D (partialV D f)) (s,v)) s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let I := Ioo (s - δ) (s + δ)
  let J := Ioo (v - δ) (v + δ)
  have hs : s ∈ I := ⟨by linarith, by linarith⟩
  have hv : v ∈ J := ⟨by linarith, by linarith⟩
  have hI : I.OrdConnected := ordConnected_Ioo
  have hJ : J.OrdConnected := ordConnected_Ioo
  have hIn : I.Nontrivial := ⟨s, hs, s + δ / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  have hJn : J.Nontrivial := ⟨v, hv, v + δ / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  have hsub : I ×ˢ J ⊆ D := by
    apply subset_trans _ hball
    rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
  have hQ := (Ode4.bn08_rectangle_calculus hI hJ hIn hJn).1
  have hMsub := CovRootA.mixedIteratePartialV_subset hsub hD hQ 0
    (hf.of_le (by exact_mod_cast (show 2 ≤ j + 2 by omega)))
    (hM.of_le (by simp))
  have hMlocal : ContDiffOn ℝ (j + 1 : ℕ)
      (partialU (I ×ˢ J) (partialV (I ×ˢ J) f)) (I ×ˢ J) :=
    (hM.mono hsub).congr (fun q hq => hMsub hq)
  have htransport := Ode4.bn08_top_transverse_transport hI hJ hIn hJn j
    (hf.mono hsub) hMlocal (fun _ _ => rfl) (s,v) ⟨hs,hv⟩
  have hsource := CovRootA.mixedIteratePartialV_subset hsub hD hQ (j + 1)
    (hf.of_le (by exact_mod_cast (show 2 ≤ j + 2 by omega))) hM
    (show (s,v) ∈ I ×ˢ J from ⟨hs,hv⟩)
  have hd := htransport.hasDerivAt (isOpen_Ioo.mem_nhds hs)
  rw [← hsource]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact (CovRootA.iteratePartialV_subset hsub hD hQ (j + 2) hf (show (t,v) ∈ I ×ˢ J from ⟨ht,hv⟩)).symm

private theorem backward_interval_representation {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) :
    f a = f b + ∫ x in b..a, g x := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf hd
    (hg.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_symm, hFTC]
  ring

private theorem weighted_scalar_slice_derivative
    {R X : ℝ → ℝ} {x dr dx G : ℝ}
    (hr : HasDerivAt R dr x) (hX : HasDerivAt X dx x)
    (hpos : 0 < R x) (hEq : 2 * R x * dx = -dr * X x + G) :
    HasDerivAt (fun y => Real.sqrt (R y) * X y)
      (G / (2 * Real.sqrt (R x))) x := by
  have hd := (hr.sqrt hpos.ne').mul hX
  have hs : Real.sqrt (R x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have heq : dr / (2 * Real.sqrt (R x)) * X x + Real.sqrt (R x) * dx =
      G / (2 * Real.sqrt (R x)) := by
    field_simp [hs]
    rw [Real.sq_sqrt hpos.le]
    linarith only [hEq]
  rw [← heq]
  exact hd

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, C23 scalar and lapse
integrations). The landed commuted equations give the curve-to-ray
representations on a contained characteristic segment in a positive-radius side domain. In the
weighted scalar equations the top-order scalar derivative cancels
from the integrand. Only the open segment needs to lie in the interior, so the
closed segment can terminate on the curved matching boundary. All four
active integrands are measurable after extension by zero. -/
theorem seamC3S1_scalarLapseRepresentationsOnContainedSlice
    {a b w Λ : ℝ} {μ : Measure ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hrpos : ∀ p ∈ D, 0 < r p) (hcl : D ⊆ closure (interior D))
    (hsmap : MapsTo (fun x : ℝ => (x,w)) (Icc a b) D)
    (hsopen : MapsTo (fun x : ℝ => (x,w)) (Ioo a b) (interior D)) :
    let U := partialU D
    let V := partialV D
    let L := fun p => Real.log (Ω p)
    let M := U (V φ)
    let H := U (V r)
    let G₂ := fun p => (-3 * V r p * M p - H p * V φ p -
      V (V r) p * U φ p) / (2 * Real.sqrt (r p))
    let G₃ := fun p => (-5 * V r p * V M p - 4 * V (V r) p * M p -
      2 * H p * V (V φ) p - V H p * V φ p - V (V (V r)) p * U φ p) /
        (2 * Real.sqrt (r p))
    let N₂ := fun p => -(U φ p * V (V φ) p + M p * V φ p) + Λ / 2 * V Ω p
    let N₃ := fun p => -(U φ p * V (V (V φ)) p + 2 * M p * V (V φ) p +
      V M p * V φ p) + Λ / 2 * V (V Ω) p
    Real.sqrt (r (a,w)) * V (V φ) (a,w) =
      Real.sqrt (r (b,w)) * V (V φ) (b,w) + (∫ x in b..a, G₂ (x,w)) ∧
    Real.sqrt (r (a,w)) * V (V (V φ)) (a,w) =
      Real.sqrt (r (b,w)) * V (V (V φ)) (b,w) + (∫ x in b..a, G₃ (x,w)) ∧
    V (V L) (a,w) = V (V L) (b,w) + (∫ x in b..a, N₂ (x,w)) ∧
    V (V (V L)) (a,w) = V (V (V L)) (b,w) + (∫ x in b..a, N₃ (x,w)) ∧
      AEStronglyMeasurable ((Ioc a b).indicator (fun x => G₂ (x,w))) μ ∧
      AEStronglyMeasurable ((Ioc a b).indicator (fun x => G₃ (x,w))) μ ∧
      AEStronglyMeasurable ((Ioc a b).indicator (fun x => N₂ (x,w))) μ ∧
      AEStronglyMeasurable ((Ioc a b).indicator (fun x => N₃ (x,w))) μ := by
  dsimp only
  let U := partialU D
  let V := partialV D
  let L := fun p => Real.log (Ω p)
  let M := U (V φ)
  let H := U (V r)
  let G₂ := fun p => (-3 * V r p * M p - H p * V φ p -
    V (V r) p * U φ p) / (2 * Real.sqrt (r p))
  let G₃ := fun p => (-5 * V r p * V M p - 4 * V (V r) p * M p -
    2 * H p * V (V φ) p - V H p * V φ p - V (V (V r)) p * U φ p) /
      (2 * Real.sqrt (r p))
  let N₂ := fun p => -(U φ p * V (V φ) p + M p * V φ p) + Λ / 2 * V Ω p
  let N₃ := fun p => -(U φ p * V (V (V φ)) p + 2 * M p * V (V φ) p +
    V M p * V φ p) + Λ / 2 * V (V Ω) p
  have hD := hsol.2.1
  rcases Ode4.bn08_sources hsol (by norm_num) hrpos with
    ⟨hφ, hL, hr, hF, hG, hR, heφ, heL, her⟩
  have hM : ContDiffOn ℝ 2 M D := hF.congr (fun p hp => heφ hp)
  have hN : ContDiffOn ℝ 2 (U (V L)) D := hG.congr (fun p hp => heL hp)
  have hH : ContDiffOn ℝ 3 H D := hR.congr (fun p hp => her hp)
  have hφ₁ := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have hφ₂ := DoubleNull.contDiffOn_partialV (n := 1) hφ₁ hD
  have hφ₃ := DoubleNull.contDiffOn_partialV (n := 0) hφ₂ hD
  have hφU := DoubleNull.contDiffOn_partialU (n := 2) hφ hD
  have hr₁ := DoubleNull.contDiffOn_partialV (n := 3) hr hD
  have hr₂ := DoubleNull.contDiffOn_partialV (n := 2) hr₁ hD
  have hr₃ := DoubleNull.contDiffOn_partialV (n := 1) hr₂ hD
  have hVM := DoubleNull.contDiffOn_partialV (n := 1) hM hD
  have hVH := DoubleNull.contDiffOn_partialV (n := 2) hH hD
  have hL₁ := DoubleNull.contDiffOn_partialV (n := 2) hL hD
  have hL₂ := DoubleNull.contDiffOn_partialV (n := 1) hL₁ hD
  have hL₃ := DoubleNull.contDiffOn_partialV (n := 0) hL₂ hD
  have hΩ₁ := DoubleNull.contDiffOn_partialV (n := 2) hsol.2.2.1 hD
  have hΩ₂ := DoubleNull.contDiffOn_partialV (n := 1) hΩ₁ hD
  have hcomp {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f D) :
      ContinuousOn (fun x : ℝ => f (x,w)) (Icc a b) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn hsmap
  have hden : ContinuousOn (fun x : ℝ => 2 * Real.sqrt (r (x,w))) (Icc a b) :=
    continuousOn_const.mul (hcomp hr.continuousOn).sqrt
  have hne (x : ℝ) (hx : x ∈ Icc a b) : 2 * Real.sqrt (r (x,w)) ≠ 0 :=
    (mul_pos two_pos (Real.sqrt_pos.mpr (hrpos (x,w) (hsmap hx)))).ne'
  have hseg (x : ℝ) (hx : x ∈ Ioo a b) : (x,w) ∈ D := interior_subset (hsopen hx)
  have hscalar := fun (x : ℝ) (hx : x ∈ Ioo a b) =>
    Ode4.bn08_phi_commuted hsol (by norm_num) hrpos hcl (hseg x hx)
  have hlapse := fun (x : ℝ) (hx : x ∈ Ioo a b) =>
    Ode4.bn08_log_commuted hsol (by norm_num) hcl (hseg x hx)
  have hdr (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun y => r (y,w)) (U r (x,w)) x := by
    have hline := (hasDerivAt_id x).prodMk (hasDerivAt_const x w)
    have hdiff := hr.differentiableOn (by norm_num) (x,w) (hseg x hx)
    exact (hdiff.hasFDerivWithinAt.hasFDerivAt
      (mem_interior_iff_mem_nhds.mp (hsopen hx))).comp_hasDerivAt x hline
  have htrace₂ (x : ℝ) (hx : x ∈ Ioo a b) :=
    transverse_derivative_interior hD (hsopen hx) 0 (hφ.of_le (by norm_num))
      (hM.of_le (by norm_num))
  have htrace₃ (x : ℝ) (hx : x ∈ Ioo a b) :=
    transverse_derivative_interior hD (hsopen hx) 1 hφ hM
  have hlog₂ (x : ℝ) (hx : x ∈ Ioo a b) :=
    transverse_derivative_interior hD (hsopen hx) 0 (hL.of_le (by norm_num))
      (hN.of_le (by norm_num))
  have hlog₃ (x : ℝ) (hx : x ∈ Ioo a b) :=
    transverse_derivative_interior hD (hsopen hx) 1 hL hN
  simp only [Nat.zero_add, Nat.reduceAdd, Function.iterate_succ_apply',
    Function.iterate_zero, id_eq] at htrace₂ htrace₃ hlog₂ hlog₃
  have hG₂ : ContinuousOn (fun x => G₂ (x,w)) (Icc a b) := by
    exact (((continuousOn_const.mul (hcomp hr₁.continuousOn)).mul
        (hcomp hM.continuousOn)).sub ((hcomp hH.continuousOn).mul
        (hcomp hφ₁.continuousOn)) |>.sub ((hcomp hr₂.continuousOn).mul
        (hcomp hφU.continuousOn))).div hden hne
  have hG₃ : ContinuousOn (fun x => G₃ (x,w)) (Icc a b) := by
    exact (((((continuousOn_const.mul (hcomp hr₁.continuousOn)).mul
        (hcomp hVM.continuousOn)).sub ((continuousOn_const.mul (hcomp hr₂.continuousOn)).mul
        (hcomp hM.continuousOn))).sub ((continuousOn_const.mul (hcomp hH.continuousOn)).mul
        (hcomp hφ₂.continuousOn))).sub ((hcomp hVH.continuousOn).mul
        (hcomp hφ₁.continuousOn)) |>.sub ((hcomp hr₃.continuousOn).mul
        (hcomp hφU.continuousOn))).div hden hne
  have hN₂ : ContinuousOn (fun x => N₂ (x,w)) (Icc a b) := by
    exact (((hcomp hφU.continuousOn).mul (hcomp hφ₂.continuousOn)).add
      ((hcomp hM.continuousOn).mul (hcomp hφ₁.continuousOn))).neg.add
        (continuousOn_const.mul (hcomp hΩ₁.continuousOn))
  have hN₃ : ContinuousOn (fun x => N₃ (x,w)) (Icc a b) := by
    exact ((((hcomp hφU.continuousOn).mul (hcomp hφ₃.continuousOn)).add
      ((continuousOn_const.mul (hcomp hM.continuousOn)).mul (hcomp hφ₂.continuousOn))).add
      ((hcomp hVM.continuousOn).mul (hcomp hφ₁.continuousOn))).neg.add
        (continuousOn_const.mul (hcomp hΩ₂.continuousOn))
  have measurable_on_slice {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
      AEStronglyMeasurable ((Ioc a b).indicator g) μ :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
      ((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := μ) measurableSet_Ioc)
  refine ⟨backward_interval_representation
      (f := fun x => Real.sqrt (r (x,w)) * V (V φ) (x,w)) hab hG₂
        ((hcomp hr.continuousOn).sqrt.mul (hcomp hφ₂.continuousOn)) ?_,
    backward_interval_representation
      (f := fun x => Real.sqrt (r (x,w)) * V (V (V φ)) (x,w)) hab hG₃
        ((hcomp hr.continuousOn).sqrt.mul (hcomp hφ₃.continuousOn)) ?_,
    backward_interval_representation (f := fun x => V (V L) (x,w)) hab hN₂
      (hcomp hL₂.continuousOn) ?_,
    backward_interval_representation (f := fun x => V (V (V L)) (x,w)) hab hN₃
      (hcomp hL₃.continuousOn) ?_,
    measurable_on_slice hG₂, measurable_on_slice hG₃, measurable_on_slice hN₂,
    measurable_on_slice hN₃⟩
  · intro x hx
    apply weighted_scalar_slice_derivative (hdr x hx) (htrace₂ x hx)
      (hrpos (x,w) (hseg x hx))
    have he := (hscalar x hx).1
    linear_combination he
  · intro x hx
    apply weighted_scalar_slice_derivative (hdr x hx) (htrace₃ x hx)
      (hrpos (x,w) (hseg x hx))
    have he := (hscalar x hx).2
    linear_combination he
  · intro x hx
    have he := (hlapse x hx).1
    change HasDerivAt (fun t => V (V L) (t,w))
      (-(U φ (x,w) * V (V φ) (x,w) + M (x,w) * V φ (x,w)) + Λ / 2 * V Ω (x,w)) x
    have hforce : V (U (V L)) (x,w) =
        -(U φ (x,w) * V (V φ) (x,w) + M (x,w) * V φ (x,w)) + Λ / 2 * V Ω (x,w) := by
      change 2 * V (U (V L)) (x,w) =
        -2 * (U φ (x,w) * V (V φ) (x,w) + M (x,w) * V φ (x,w)) + Λ * V Ω (x,w) at he
      linarith only [he]
    rw [← hforce]
    exact hlog₂ x hx
  · intro x hx
    have he := (hlapse x hx).2
    change HasDerivAt (fun t => V (V (V L)) (t,w))
      (-(U φ (x,w) * V (V (V φ)) (x,w) + 2 * M (x,w) * V (V φ) (x,w) +
        V M (x,w) * V φ (x,w)) + Λ / 2 * V (V Ω) (x,w)) x
    have hforce : V (V (U (V L))) (x,w) =
        -(U φ (x,w) * V (V (V φ)) (x,w) + 2 * M (x,w) * V (V φ) (x,w) +
          V M (x,w) * V φ (x,w)) + Λ / 2 * V (V Ω) (x,w) := by
      change 2 * V (V (U (V L))) (x,w) =
        -2 * (U φ (x,w) * V (V (V φ)) (x,w) + 2 * M (x,w) * V (V φ) (x,w) +
          V M (x,w) * V φ (x,w)) + Λ * V (V Ω) (x,w) at he
      linarith only [he]
    rw [← hforce]
    exact hlog₃ x hx

end CriticalCollapse.NonColl
