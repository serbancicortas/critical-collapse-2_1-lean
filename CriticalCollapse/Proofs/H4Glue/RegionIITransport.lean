module

public import CriticalCollapse.Proofs.Trans.H4Commuted
public import CriticalCollapse.Proofs.Hyp51.Order45

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory B0.Hyp51

/-- Graph node H4-RII (H4-CHECK L165–173): integrate the landed
three-times commuted transport along a fixed ingoing ray. The integral
has precisely the source orientation and no moving-endpoint term.
All derivatives are the frozen within-rectangle derivatives. -/
theorem h4Rii_transport_integral {Q : Rectangle} {Λ u a V : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 4 Λ Q.domain Ω r φ)
    (hr : ∀ p ∈ Q.domain, 0 < r p) (hua : u ≤ a)
    (hmap : ∀ x ∈ Icc u a, (x,V) ∈ Q.domain) :
    v Q 3 (fun p => Real.sqrt (r p)*partialV Q.domain φ p) (u,V) =
      v Q 3 (fun p => Real.sqrt (r p)*partialV Q.domain φ p) (a,V)+
        ∫ x in u..a, v Q 3
          (fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p))) (x,V) := by
  let F := fun p => Real.sqrt (r p)*partialV Q.domain φ p
  let S := fun p => partialV Q.domain r p*partialU Q.domain φ p/(2*Real.sqrt (r p))
  have hr4 : ContDiffOn ℝ 4 r Q.domain := hsol.2.2.2.1.of_le (by norm_num)
  have hφ4 : ContDiffOn ℝ 4 φ Q.domain := hsol.2.2.2.2.1
  have hsqrt : ContDiffOn ℝ 3 (fun p => Real.sqrt (r p)) Q.domain :=
    (hr4.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')
  have hF : ContDiffOn ℝ 3 F Q.domain :=
    hsqrt.mul (Calc.contDiffOn_partialV Q.unique hφ4)
  have hS : ContDiffOn ℝ 3 S Q.domain :=
    ((Calc.contDiffOn_partialV Q.unique hr4).mul
      (Calc.contDiffOn_partialU Q.unique hφ4)).div
      (contDiffOn_const.mul hsqrt)
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hr p hp)).ne')
  have hFc : ContinuousOn (fun x => v Q 3 F (x,V)) (Icc u a) :=
    (v_regular Q 3 0 hF).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hmap
  have hSc : ContinuousOn (fun x => v Q 3 S (x,V)) (Icc u a) :=
    (v_regular Q 3 0 hS).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hmap
  have hd : ∀ x ∈ Ioo u a, HasDerivAt (fun x => v Q 3 F (x,V))
      (-v Q 3 S (x,V)) x := by
    intro x hx
    have hh := Trans.h4Trans_commuted_slice Q.ordI Q.nontrivialI Q.ordJ Q.nontrivialJ
      hsol (by norm_num : 1 ≤ 3) (by norm_num : 3+1 ≤ 4) hr (hmap x ⟨hx.1.le,hx.2.le⟩)
    exact (hh.mono (fun y hy => (hmap y hy).1)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hua hFc hd
    (hSc.neg.intervalIntegrable_of_Icc hua)
  rw [intervalIntegral.integral_neg] at hi
  change v Q 3 F (u,V) = v Q 3 F (a,V)+(∫ x in u..a, v Q 3 S (x,V))
  linarith only [hi]

end CriticalCollapse.H4Glue
