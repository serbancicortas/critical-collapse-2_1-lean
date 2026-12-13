module

public import CriticalCollapse.Proofs.Ri211.PowerSlices

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory CentreExt

/-- Graph node RIA-ES: the full incoming power
forcing integral, with source coefficient four before the 4*C0 prefactor.
The only scalar input is its actual incoming L2 flux. -/
theorem riaEs_incoming_power_flux {u v K R d M : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hK : 0 < K) (hR : 0 ≤ R) (hRU : R ≤ |u|) (hd : 3/4 ≤ d) (hM : 0 ≤ M)
    (hbound : K*|u|^(d+2) ≤ |v|) {a : ℝ × ℝ → ℝ}
    (ha : ContinuousOn a (centreTriangle u v)) :
    let δ := (1-d)*(3+2*d)/2
    let W := R*|u|^(2*δ)
    (∀ t ∈ Icc u v, (∫ s in u..t, (a (s,t))^2) ≤ M*W) →
    R*(∫ s in u..v, ∫ t in s..v, |s|^(d-1/2)*|t|^(-d-1/2)*|a (s,t)|) ≤
      4*K^(1/2-d)*Real.sqrt M*W := by
  intro δ W hflux
  have hu := huv.trans_lt hv
  let w := fun p : ℝ × ℝ => |p.1|^(d-1/2)*|p.2|^(-d-1/2)
  let k := fun t : ℝ => |u|^d*|t|^(-d-1/2)
  have hw : ContinuousOn w (centreTriangle u v) :=
    (continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (abs_pos.mpr ((hp.2.1.trans hp.2.2).trans_lt hv).ne).ne')).mul
      (continuous_snd.abs.continuousOn.rpow_const (fun p hp => Or.inl (abs_pos.mpr (hp.2.2.trans_lt hv).ne).ne'))
  have hk : ContinuousOn k (Icc u v) := continuousOn_const.mul
    (continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_pos.mpr (ht.2.trans_lt hv).ne).ne'))
  have hk0 : ∀ t ∈ Icc u v, 0 ≤ k t := by intro t _; dsimp [k]; positivity
  have hSch := riaEs_incoming_schwarz huv (show 0 ≤ M*W by dsimp [W]; positivity)
    hw ha hk hk0 (fun t ht => riaEs_incoming_kernel_square ht.1 (ht.2.trans_lt hv) hd) hflux
  have hwa : ∀ p, |w p| = w p := by intro p; apply abs_of_nonneg; dsimp [w]; positivity
  simp only [hwa] at hSch
  have hki : (∫ t in u..v, k t) ≤ 4*|u|^d*|v|^(1/2-d) := by
    dsimp [k]
    rw [intervalIntegral.integral_const_mul]
    have hh := mul_le_mul_of_nonneg_left (riaEs_incoming_power_integral huv hv hd)
      (Real.rpow_nonneg (abs_nonneg u) d)
    nlinarith only [hh]
  have hm := mul_le_mul_of_nonneg_left hSch hR
  have hm' := mul_le_mul_of_nonneg_left hki (show 0 ≤ R*Real.sqrt (M*W) by positivity)
  have hfac := riaEs_power_flux_factor (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne) hK hR hRU
    (show 1/2 ≤ d by linarith only [hd]) hM hbound
  dsimp only [w] at hm
  nlinarith only [hm,hm',hfac]

/-- Graph node RIA-ES: the full first outgoing
power forcing integral, with source coefficient two before its 2*C0 prefactor.
The second outgoing kernel is riaEs_w2_integral. -/
theorem riaEs_outgoing_power_flux {u v K R d M : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hK : 0 < K) (hR : 0 ≤ R) (hRU : R ≤ |u|) (hd : 3/4 ≤ d) (hM : 0 ≤ M)
    (hbound : K*|u|^(d+2) ≤ |v|) {b : ℝ × ℝ → ℝ}
    (hb : ContinuousOn b (centreTriangle u v)) :
    let δ := (1-d)*(3+2*d)/2
    let W := R*|u|^(2*δ)
    (∀ s ∈ Icc u v, (∫ t in s..v, (b (s,t))^2) ≤ M*W) →
    R*(∫ s in u..v, ∫ t in s..v, |s|^(d-1)*|t|^(-d)*|b (s,t)|) ≤
      2*K^(1/2-d)*Real.sqrt M*W := by
  intro δ W hflux
  have hu := huv.trans_lt hv
  have hdpos : 0 < d := by linarith only [hd]
  let w := fun p : ℝ × ℝ => |p.1|^(d-1)*|p.2|^(-d)
  let k := fun s : ℝ => Real.sqrt 2*|s|^(d-1)*|v|^(1/2-d)
  have hw : ContinuousOn w (centreTriangle u v) :=
    (continuous_fst.abs.continuousOn.rpow_const (fun p hp => Or.inl (abs_pos.mpr ((hp.2.1.trans hp.2.2).trans_lt hv).ne).ne')).mul
      (continuous_snd.abs.continuousOn.rpow_const (fun p hp => Or.inl (abs_pos.mpr (hp.2.2.trans_lt hv).ne).ne'))
  have hk : ContinuousOn k (Icc u v) := (continuousOn_const.mul
    (continuous_abs.continuousOn.rpow_const (fun s hs => Or.inl (abs_pos.mpr (hs.2.trans_lt hv).ne).ne'))).mul continuousOn_const
  have hk0 : ∀ s ∈ Icc u v, 0 ≤ k s := by intro s _; dsimp [k]; positivity
  have hSch := riaEs_outgoing_schwarz huv (show 0 ≤ M*W by dsimp [W]; positivity)
    hw hb hk hk0 (fun s hs => riaEs_outgoing_kernel_square hs.2 hv hd) hflux
  have hwa : ∀ p, |w p| = w p := by intro p; apply abs_of_nonneg; dsimp [w]; positivity
  simp only [hwa] at hSch
  have hki : (∫ s in u..v, k s) ≤ 2*|u|^d*|v|^(1/2-d) := by
    have he : (∫ s in u..v, k s) = (Real.sqrt 2*|v|^(1/2-d))*(∫ s in u..v, |s|^(d-1)) := by
      dsimp [k]
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (riaEs_positive_power_integral huv hv hdpos)
      (show 0 ≤ Real.sqrt 2*|v|^(1/2-d) by positivity)
    have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hcoef : Real.sqrt 2/d ≤ 2 := (div_le_iff₀ hdpos).2 (by
      have hn := Real.sqrt_nonneg (2:ℝ)
      nlinarith only [hsq,hd,hn])
    have hm := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ |u|^d*|v|^(1/2-d) by positivity)
    calc
      Real.sqrt 2*|v|^(1/2-d)*(∫ s in u..v, |s|^(d-1))
          ≤ Real.sqrt 2*|v|^(1/2-d)*(|u|^d/d) := hh
      _ = (Real.sqrt 2/d)*(|u|^d*|v|^(1/2-d)) := by field_simp
      _ ≤ 2*(|u|^d*|v|^(1/2-d)) := hm
      _ = 2*|u|^d*|v|^(1/2-d) := by ring
  have hm := mul_le_mul_of_nonneg_left hSch hR
  have hm' := mul_le_mul_of_nonneg_left hki (show 0 ≤ R*Real.sqrt (M*W) by positivity)
  have hfac := riaEs_power_flux_factor (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne) hK hR hRU
    (show 1/2 ≤ d by linarith only [hd]) hM hbound
  dsimp only [w] at hm
  nlinarith only [hm,hm',hfac]

end CriticalCollapse.Ri211
