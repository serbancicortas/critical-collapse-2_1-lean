module

public import CriticalCollapse.Proofs.Ria279.ClippedWeightedSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt Ri211

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L153–157: source power-kernel
bulk bound with scalar fluxes only on segments contained in Delta.
The constant 8 is independent of the clipping seam. -/
theorem r63b3srcClipped_incomingBulk7 {u v seam d R F : ℝ} (huv : u ≤ v)
    (hv : v < 0) (hseam : u ≤ seam) (hd : 3/4 ≤ d) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hgap : v-u ≤ 4*R) {a : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (clippedDelta7 u v seam))
    (hflux : ∀ t ∈ Icc u v, (∫ s in u..min t seam, (a (s,t))^2) ≤ F) :
    (∫ s in u..min v seam, ∫ t in s..v, |s|^(d-1/2)*|t|^(-d-1/2)*|a (s,t)|) ≤
      8*Real.sqrt F*Real.sqrt R*(|u|/|v|)^(d-1/2) := by
  let w := fun p : ℝ × ℝ => |p.1|^(d-1/2)*|p.2|^(-d-1/2)
  let k := fun t : ℝ => 2*Real.sqrt R*|u|^(d-1/2)*|t|^(-d-1/2)
  have hw : ContinuousOn w (centreTriangle u v) :=
    (continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl
      (abs_pos.mpr ((hp.2.1.trans hp.2.2).trans_lt hv).ne).ne')).mul
    (continuous_snd.abs.continuousOn.rpow_const (fun p hp => Or.inl
      (abs_pos.mpr (hp.2.2.trans_lt hv).ne).ne'))
  have hk : ContinuousOn k (Icc u v) := continuousOn_const.mul
    (continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl
      (abs_pos.mpr (ht.2.trans_lt hv).ne).ne'))
  have hh := r63b3srcClipped_incomingWeighted7 huv hseam hF
    (hw.mono (fun _ hp => ⟨hp.1,(le_min_iff.mp hp.2.1).1,hp.2.2⟩)) ha hk
    (fun _ _ => by dsimp [k]; positivity)
    (fun t ht => r63b3srcClipped_incomingKernel7 huv hv hseam ht hd hR hgap) hflux
  have hab : ∀ p, |w p| = w p := fun p => abs_of_nonneg (by dsimp [w]; positivity)
  simp only [hab] at hh
  have hi : (∫ t in u..v, k t) ≤
      8*Real.sqrt R*|u|^(d-1/2)*|v|^(1/2-d) := by
    dsimp [k]
    rw [intervalIntegral.integral_const_mul]
    have hm := mul_le_mul_of_nonneg_left (riaEs_incoming_power_integral huv hv hd)
      (show 0 ≤ 2*Real.sqrt R*|u|^(d-1/2) by positivity)
    nlinarith only [hm]
  have he : |u|^(d-1/2)*|v|^(1/2-d) = (|u|/|v|)^(d-1/2) := by
    rw [Real.div_rpow (abs_nonneg u) (abs_nonneg v),
      div_eq_mul_inv (|u|^(d-1/2)) (|v|^(d-1/2)),
      ← Real.rpow_neg (abs_nonneg v)]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg F)
  dsimp only [w] at hh
  calc
    _ ≤ Real.sqrt F*(∫ t in u..v, k t) := hh
    _ ≤ Real.sqrt F*(8*Real.sqrt R*|u|^(d-1/2)*|v|^(1/2-d)) := hm
    _ = _ := by rw [← he]; ring

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L153–157: source power-kernel
bulk bound with scalar fluxes only on segments contained in Delta.
The constant 8 is independent of the clipping seam. -/
theorem r63b3srcClipped_outgoingBulk7 {u v seam d R F : ℝ} (huv : u ≤ v)
    (hv : v < 0) (hseam : u ≤ seam) (hd : 3/4 ≤ d) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hgap : v-u ≤ 4*R) {b : ℝ × ℝ → ℝ}
    (hb : ContinuousOn b (clippedDelta7 u v seam))
    (hflux : ∀ s ∈ Icc u (min v seam), (∫ t in s..v, (b (s,t))^2) ≤ F) :
    (∫ s in u..min v seam, ∫ t in s..v, |s|^(d-1)*|t|^(-d)*|b (s,t)|) ≤
      8*Real.sqrt F*Real.sqrt R*(|u|/|v|)^(d-1/2) := by
  let w := fun p : ℝ × ℝ => |p.1|^(d-1)*|p.2|^(-d)
  let k := fun s : ℝ => Real.sqrt 2*|s|^(d-1)*|v|^(1/2-d)
  have hw : ContinuousOn w (centreTriangle u v) :=
    (continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl
      (abs_pos.mpr ((hp.2.1.trans hp.2.2).trans_lt hv).ne).ne')).mul
    (continuous_snd.abs.continuousOn.rpow_const (fun p hp => Or.inl
      (abs_pos.mpr (hp.2.2.trans_lt hv).ne).ne'))
  have hk : ContinuousOn k (Icc u v) := (continuousOn_const.mul
    (continuous_abs.continuousOn.rpow_const (fun s hs => Or.inl
      (abs_pos.mpr (hs.2.trans_lt hv).ne).ne'))).mul continuousOn_const
  have hh := r63b3srcClipped_outgoingWeighted7 huv hseam hF
    (hw.mono (fun _ hp => ⟨hp.1,(le_min_iff.mp hp.2.1).1,hp.2.2⟩)) hb hk
    (fun _ _ => by dsimp [k]; positivity)
    (fun s hs => riaEs_outgoing_kernel_square (hs.2.trans (min_le_left _ _)) hv hd) hflux
  have hab : ∀ p, |w p| = w p := fun p => abs_of_nonneg (by dsimp [w]; positivity)
  simp only [hab] at hh
  have hi : (∫ s in u..v, k s) ≤
      8*Real.sqrt R*|u|^(d-1/2)*|v|^(1/2-d) := by
    have he : (∫ s in u..v, k s) =
        (Real.sqrt 2*|v|^(1/2-d))*(∫ s in u..v, |s|^(d-1)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp [k]
      ring
    rw [he]
    have hm := mul_le_mul_of_nonneg_left (improveA1_outer_power huv hv hd hR hgap)
      (show 0 ≤ Real.sqrt 2*|v|^(1/2-d) by positivity)
    have htwo : Real.sqrt 2 ≤ 2 := by
      have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      nlinarith only [hh,Real.sqrt_nonneg (2:ℝ)]
    have hm' := mul_le_mul_of_nonneg_right htwo
      (show 0 ≤ 4*Real.sqrt R*|u|^(d-1/2)*|v|^(1/2-d) by positivity)
    nlinarith only [hm,hm']
  have he : |u|^(d-1/2)*|v|^(1/2-d) = (|u|/|v|)^(d-1/2) := by
    rw [Real.div_rpow (abs_nonneg u) (abs_nonneg v),
      div_eq_mul_inv (|u|^(d-1/2)) (|v|^(d-1/2)),
      ← Real.rpow_neg (abs_nonneg v)]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg F)
  dsimp only [w] at hh
  calc
    _ ≤ Real.sqrt F*(∫ s in u..v, k s) := hh
    _ ≤ Real.sqrt F*(8*Real.sqrt R*|u|^(d-1/2)*|v|^(1/2-d)) := hm
    _ = _ := by rw [← he]; ring

end CriticalCollapse.Ria279
