module

public import CriticalCollapse.Proofs.Ri211.PowerFlux
public import CriticalCollapse.Proofs.Ri211.LogFlux

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt Ri211

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1158–1161): the incoming squared kernel retains the triangle width. -/
theorem improveA1_incoming_kernel {u v t d R : ℝ} (huv : u ≤ v)
    (hv : v < 0) (ht : t ∈ Icc u v) (hd : 3/4 ≤ d)
    (hR : 0 ≤ R) (hgap : v-u ≤ 4*R) :
    (∫ s in u..t, (|s|^(d-1/2)*|t|^(-d-1/2))^2) ≤
      (2*Real.sqrt R*|u|^(d-1/2)*|t|^(-d-1/2))^2 := by
  have hu : u < 0 := huv.trans_lt hv
  have ht0 : t < 0 := ht.2.trans_lt hv
  have hc : ContinuousOn (fun s : ℝ => (|s|^(d-1/2)*|t|^(-d-1/2))^2) (Icc u t) := by
    apply ContinuousOn.pow
    exact (continuous_abs.continuousOn.rpow_const
      (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt ht0).ne).ne')).mul continuousOn_const
  have hh := intervalIntegral.integral_mono_on ht.1
    (hc.intervalIntegrable_of_Icc (μ := volume) ht.1)
    (intervalIntegrable_const (c := (|u|^(d-1/2)*|t|^(-d-1/2))^2))
    (fun s hs => by
      have habs : |s| ≤ |u| := by
        rw [abs_of_neg (hs.2.trans_lt ht0),abs_of_neg hu]
        linarith only [hs.1]
      have hpow := Real.rpow_le_rpow (abs_nonneg s) habs
        (show 0 ≤ d-1/2 by linarith only [hd])
      have hm := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (abs_nonneg t) (-d-1/2))
      exact pow_le_pow_left₀ (by positivity) hm 2)
  rw [intervalIntegral.integral_const] at hh
  simp only [smul_eq_mul] at hh
  have hm := mul_le_mul_of_nonneg_right (show t-u ≤ 4*R by linarith only [ht.2,hgap])
    (sq_nonneg (|u|^(d-1/2)*|t|^(-d-1/2)))
  have hs := Real.sq_sqrt hR
  nlinarith only [hh,hm,hs]

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1158–1161): incoming Schwarz integral retaining the radius weight.
F is the incoming flux bound supplied by A1. -/
theorem improveA1_incoming_schwarz {u v d R F : ℝ} (huv : u ≤ v)
    (hv : v < 0) (hd : 3/4 ≤ d) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hgap : v-u ≤ 4*R) {a : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (centreTriangle u v))
    (hflux : ∀ t ∈ Icc u v, (∫ s in u..t, (a (s,t))^2) ≤ F) :
    (∫ s in u..v, ∫ t in s..v, |s|^(d-1/2)*|t|^(-d-1/2)*|a (s,t)|) ≤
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
  have hh := riaEs_incoming_schwarz huv hF hw ha hk
    (fun _ _ => by dsimp [k]; positivity)
    (fun t ht => improveA1_incoming_kernel huv hv ht hd hR hgap) hflux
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

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1162–1164): the outer outgoing power integral retains a square
root of the triangle width. -/
theorem improveA1_outer_power {u v d R : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hd : 3/4 ≤ d) (_hR : 0 ≤ R) (hgap : v-u ≤ 4*R) :
    (∫ s in u..v, |s|^(d-1)) ≤ 4*Real.sqrt R*|u|^(d-1/2) := by
  have hc : ContinuousOn (fun s : ℝ => |s|^(d-1)) (Icc u v) :=
    continuous_abs.continuousOn.rpow_const (fun s hs => Or.inl
      (abs_pos.mpr (hs.2.trans_lt hv).ne).ne')
  have hi : (∫ s in u..v, (|s|^(d-1))^2) ≤ (2*|u|^(d-1/2))^2 := by
    have he : (fun s : ℝ => (|s|^(d-1))^2) = fun s => |s|^((2*d-1)-1) := by
      funext s
      rw [riaEs_rpow_sq (abs_nonneg s)]
      congr 1
      ring
    rw [he]
    have hepos : 0 < 2*d-1 := by linarith only [hd]
    have hh := riaEs_positive_power_integral huv hv hepos
    have hp := Real.rpow_nonneg (abs_nonneg u) (2*d-1)
    have hb : |u|^(2*d-1)/(2*d-1) ≤ 4*|u|^(2*d-1) := by
      apply (div_le_iff₀ hepos).2
      nlinarith only [hd,hp]
    have heq : (2*|u|^(d-1/2))^2 = 4*|u|^(2*d-1) := by
      rw [mul_pow,riaEs_rpow_sq (abs_nonneg u)]
      norm_num [show 2*(d-1/2)=2*d-1 by ring]
    exact (hh.trans hb).trans_eq heq.symm
  have hh := riaEs_slice_schwarz (a := fun _ => (1:ℝ)) huv (sub_nonneg.mpr huv)
    (show 0 ≤ 2*|u|^(d-1/2) by positivity) hc continuousOn_const hi
    (by simp [intervalIntegral.integral_const])
  have he : (∫ s in u..v, |s|^(d-1)) ≤ 2*|u|^(d-1/2)*Real.sqrt (v-u) := by
    simpa only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_one,mul_one] using hh
  have hs : Real.sqrt (v-u) ≤ 2*Real.sqrt R := by
    have hh := Real.sqrt_le_sqrt hgap
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hh
    norm_num at hh
    exact hh
  nlinarith only [he,mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*|u|^(d-1/2) by positivity)]

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1162–1164): the first outgoing Schwarz integral has the same
radius weight as the incoming one. -/
theorem improveA1_outgoing_schwarz {u v d R F : ℝ} (huv : u ≤ v)
    (hv : v < 0) (hd : 3/4 ≤ d) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hgap : v-u ≤ 4*R) {b : ℝ × ℝ → ℝ}
    (hb : ContinuousOn b (centreTriangle u v))
    (hflux : ∀ s ∈ Icc u v, (∫ t in s..v, (b (s,t))^2) ≤ F) :
    (∫ s in u..v, ∫ t in s..v, |s|^(d-1)*|t|^(-d)*|b (s,t)|) ≤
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
  have hh := riaEs_outgoing_schwarz huv hF hw hb hk
    (fun _ _ => by dsimp [k]; positivity)
    (fun s hs => riaEs_outgoing_kernel_square hs.2 hv hd) hflux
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

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1164): the outgoing logarithmic Schwarz integral before converting
the Region-I logarithmic ratio. -/
theorem improveA1_log_schwarz {u v F : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hF : 0 ≤ F) {b : ℝ × ℝ → ℝ}
    (hb : ContinuousOn b (centreTriangle u v))
    (hflux : ∀ s ∈ Icc u v, (∫ t in s..v, (b (s,t))^2) ≤ F) :
    (∫ s in u..v, ∫ t in s..v, Real.sqrt (|s|/|t|)*|b (s,t)|) ≤
      Real.sqrt F*((v-u)*Real.sqrt (|u| *Real.log (|u|/|v|))) := by
  have hu := huv.trans_lt hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hV : 0 < |v| := abs_pos.mpr hv.ne
  have hVU : |v| ≤ |u| := by rw [abs_of_neg hu,abs_of_neg hv]; linarith only [huv]
  have hlog : 0 ≤ Real.log (|u|/|v|) := Real.log_nonneg ((one_le_div hV).2 hVU)
  let w := fun p : ℝ × ℝ => Real.sqrt (|p.1|/|p.2|)
  have hw : ContinuousOn w (centreTriangle u v) :=
    (continuous_fst.abs.continuousOn.div continuous_snd.abs.continuousOn
      (fun p hp => (abs_pos.mpr (hp.2.2.trans_lt hv).ne).ne')).sqrt
  have hkernel : ∀ s ∈ Icc u v, (∫ t in s..v, (w (s,t))^2) ≤
      (Real.sqrt (|u| *Real.log (|u|/|v|)))^2 := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hv
    have hsn : 0 < |s| := abs_pos.mpr hs0.ne
    have he : (∫ t in s..v, (w (s,t))^2) = |s| *Real.log (|s|/|v|) := by
      calc
        _ = ∫ t in s..v, |s| *(|t|)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro t ht
          dsimp only [w]
          rw [Real.sq_sqrt (div_nonneg (abs_nonneg _) (abs_nonneg _)),div_eq_mul_inv]
        _ = _ := by rw [intervalIntegral.integral_const_mul,integral_abs_inv hs.2 hv]
    rw [he,Real.sq_sqrt (mul_nonneg hU.le hlog)]
    have hsu : |s| ≤ |u| := by rw [abs_of_neg hs0,abs_of_neg hu]; linarith only [hs.1]
    have hsv : |v| ≤ |s| := by rw [abs_of_neg hs0,abs_of_neg hv]; linarith only [hs.2]
    exact mul_le_mul hsu
      (Real.log_le_log (div_pos hsn hV) (div_le_div_of_nonneg_right hsu hV.le))
      (Real.log_nonneg ((one_le_div hV).2 hsv)) hU.le
  have hh := riaEs_outgoing_schwarz huv hF hw hb continuousOn_const
    (fun _ _ => Real.sqrt_nonneg _) hkernel hflux
  simp only [w,abs_of_nonneg (Real.sqrt_nonneg _),intervalIntegral.integral_const,smul_eq_mul] at hh
  exact hh

end CriticalCollapse.Ria279
