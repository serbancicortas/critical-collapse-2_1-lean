module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven
public import CriticalCollapse.Proofs.LocRi191.WeightedRadius

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull Ria279 LocRi191

/-- R63B-3, RR-63B-STEPS L140–146: outgoing radius transport starts at
the centre below the seam and at the prescribed cone above the seam.
The absolute bulk uses only the radius wave equation and the crude lapse. -/
theorem r63b3_clippedRadiusV {D : Set (ℝ × ℝ)} {Λ u v seam d A : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (huv : u ≤ v) (hus : u ≤ seam) (hv : v < 0) (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hT : clippedDelta7 u v seam ⊆ D)
    (hr : ∀ p ∈ clippedDelta7 u v seam, 0 ≤ r p ∧ r p ≤ p.2-p.1)
    (hΩ : ∀ p ∈ clippedDelta7 u v seam, Ω p ≤ A*(|p.1|/|p.2|)^d) :
    |partialV D r (u,v)-1/2| ≤
      |partialV D r (min v seam,v)-1/2| + (|Λ| * A/2)*((v-u)^2*(|u|/|v|)^d) := by
  have hm : u ≤ min v seam := le_min huv hus
  have hseg (s : ℝ) (ht : s ∈ Icc u (min v seam)) :
      (s,v) ∈ clippedDelta7 u v seam := by
    exact ⟨ht.1,ht.2,le_rfl⟩
  have hD (s : ℝ) (ht : s ∈ uIcc u (min v seam)) : (s,v) ∈ D := by
    rw [uIcc_of_le hm] at ht
    exact hT (hseg s ht)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hi := Energy2.integral_partialU_segment hs.2.1
    (contDiffOn_partialV (n := 1) hr2 hs.2.1) hD
  have he : (∫ s in u..min v seam, partialU D (partialV D r) (s,v)) =
      (Λ/2) * ∫ s in u..min v seam, Ω (s,v)*r (s,v) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s ht
    have hw := (hs.2.2.2.2.2.2 (s,v) (hD s ht)).2.1
    dsimp only
    linarith only [hw]
  rw [he] at hi
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u) (b := min v seam) (f := fun s => Ω (s,v)*r (s,v))
      (C := A*(|u|/|v|)^d*(v-u)) (by
    intro s ht
    rw [uIoc_of_le hm] at ht
    have hI : s ∈ Icc u (min v seam) := ⟨ht.1.le,ht.2⟩
    have hsT := hseg s hI
    have hsv : s ≤ v := ht.2.trans (min_le_left _ _)
    have hsu : |s| ≤ |u| := by
      rw [abs_of_neg (hsv.trans_lt hv),abs_of_neg (huv.trans_lt hv)]
      exact neg_le_neg hI.1
    have hW := Real.rpow_le_rpow (show 0 ≤ |s|/|v| by positivity)
      (div_le_div_of_nonneg_right hsu (abs_nonneg v)) hd
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hs.2.2.2.2.2.1 _ (hT hsT)),
      abs_of_nonneg (hr _ hsT).1]
    exact mul_le_mul ((hΩ _ hsT).trans (mul_le_mul_of_nonneg_left hW hA))
      ((hr _ hsT).2.trans (sub_le_sub_left hI.1 _)) (hr _ hsT).1 (by positivity))
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hm)] at hb
  have hlen : min v seam-u ≤ v-u := sub_le_sub_right (min_le_left _ _) _
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hlen
    (show 0 ≤ A*(|u|/|v|)^d*(v-u) by positivity))
  have hdiff : partialV D r (u,v)-1/2 =
      partialV D r (min v seam,v)-1/2 -
      (Λ/2)*(∫ s in u..min v seam, Ω (s,v)*r (s,v)) := by linarith only [hi]
  rw [hdiff]
  have hscaled := mul_le_mul_of_nonneg_left hb' (show 0 ≤ |Λ|/2 by positivity)
  calc
    |partialV D r (min v seam,v)-1/2 -
        (Λ/2)*(∫ s in u..min v seam, Ω (s,v)*r (s,v))| ≤
      |partialV D r (min v seam,v)-1/2| +
        |(Λ/2)*(∫ s in u..min v seam, Ω (s,v)*r (s,v))| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply add_le_add le_rfl
      convert hscaled using 1 ; ring

/-- R63B-3, RR-63B-STEPS L146–147: integrating an outgoing power weight
gives both its endpoint bound and its subcritical integral bound. -/
private theorem clippedRadiusIntegral {f : ℝ → ℝ} {u v d C : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hd : 0 ≤ d) (hd1 : d < 1) (hC : 0 ≤ C)
    (hf : IntervalIntegrable f volume u v)
    (hb : ∀ t ∈ Icc u v, |f t| ≤ C*(|u|/|t|)^d) :
    |∫ t in u..v, f t| ≤ C*min ((v-u)*(|u|/|v|)^d) (|u|/(1-d)) := by
  have hY : ContinuousOn (fun t : ℝ => (|u|/|t|)^d) (Icc u v) :=
    (continuousOn_const.div continuousOn_id.abs (fun t ht =>
      (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).rpow_const (fun _ _ => Or.inr hd)
  have hy := hY.intervalIntegrable_of_Icc (μ := volume) huv
  have hmain := intervalIntegral.integral_mono_on huv hf.abs
    (hy.const_mul C) hb
  rw [intervalIntegral.integral_const_mul] at hmain
  have hpow : (∫ t in u..v, (|u|/|t|)^d) ≤ (v-u)*(|u|/|v|)^d := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on huv hy (intervalIntegrable_const (c := (|u|/|v|)^d))
        (fun t ht => Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (abs_nonneg u) (abs_pos.mpr hv.ne) (by
            rw [abs_of_neg (ht.2.trans_lt hv),abs_of_neg hv]
            exact neg_le_neg ht.2)) hd)
  have hi := (intervalIntegral.abs_integral_le_integral_abs huv (f := f)).trans hmain
  exact hi.trans (mul_le_mul_of_nonneg_left
    (le_min hpow (improveA3_power_integral huv hv hd1)) hC)

/-- R63B-3, RR-63B-STEPS L146: the incoming radius error has both
source weights. The integral runs from the centre and uses the radius
wave equation, including on segments crossing the seam. -/
theorem r63b3_clippedRadiusU {D : Set (ℝ × ℝ)} {Λ u v d A : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (huv : u ≤ v) (hv : v < 0) (hd : 0 ≤ d) (hd1 : d < 1) (hA : 0 ≤ A)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hcl : ∀ t ∈ Icc u v, (u,t) ∈ closure (interior D))
    (hc : partialU D r (u,u) = -(1/2))
    (hr : ∀ t ∈ Icc u v, 0 ≤ r (u,t) ∧ r (u,t) ≤ t-u)
    (hΩ : ∀ t ∈ Icc u v, Ω (u,t) ≤ A*(|u|/|t|)^d) :
    |partialU D r (u,v)+1/2| ≤
      (|Λ| * A/2)*min ((v-u)^2*(|u|/|v|)^d) ((v-u)*|u|/(1-d)) := by
  have he := improveA3_partialU_identity (v := v) hs
    (by simpa only [uIcc_of_le huv] using hseg)
    (by simpa only [uIcc_of_le huv] using hcl) hc
  have hcont : ContinuousOn (fun t => Ω (u,t)*r (u,t)) (Icc u v) :=
    (hs.2.2.1.continuousOn.mul hs.2.2.2.1.continuousOn).comp (by fun_prop) hseg
  have hi := clippedRadiusIntegral huv hv hd hd1
    (show 0 ≤ A*(v-u) by positivity) (hcont.intervalIntegrable_of_Icc huv) (by
      intro t ht
      rw [abs_mul,abs_of_pos (hs.2.2.2.2.2.1 _ (hseg t ht)),abs_of_nonneg (hr t ht).1]
      have hR := (hr t ht).2.trans (sub_le_sub_right ht.2 u)
      convert mul_le_mul (hΩ t ht) hR (hr t ht).1
        (show 0 ≤ A*(|u|/|t|)^d by positivity) using 1
      ring)
  rw [he,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  rw [show (|Λ|/2)*(A*(v-u)*min ((v-u)*(|u|/|v|)^d) (|u|/(1-d))) =
      (|Λ| * A/2)*((v-u)*min ((v-u)*(|u|/|v|)^d) (|u|/(1-d))) by ring]
  rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr huv)]
  congr 1
  congr 1 <;> ring

/-- R63B-3, RR-63B-STEPS L147: integration of the improved outgoing
derivative gain gives both weighted radius-error bounds. -/
theorem r63b3_clippedRadiusError {D : Set (ℝ × ℝ)} {u v d C : ℝ}
    {r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (huv : u ≤ v) (hv : v < 0) (hd : 0 ≤ d) (hd1 : d < 1) (hC : 0 ≤ C)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hzero : r (u,u) = 0)
    (hp : ∀ t ∈ Icc u v, |partialV D r (u,t)-1/2| ≤ C*((t-u)^2*(|u|/|t|)^d)) :
    |r (u,v)-(v-u)/2| ≤ C*min ((v-u)^3*(|u|/|v|)^d) ((v-u)^2*|u|/(1-d)) := by
  have hcont : ContinuousOn (fun t => partialV D r (u,t)) (Icc u v) :=
    (contDiffOn_partialV (n := 1) hr hD).continuousOn.comp (by fun_prop) hseg
  have hi := hcont.intervalIntegrable_of_Icc (μ := volume) huv
  have he : (∫ t in u..v, partialV D r (u,t)-1/2) = r (u,v)-(v-u)/2 := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      Energy2.integral_partialV_segment hD (hr.of_le (by norm_num))
        (by simpa only [uIcc_of_le huv] using hseg), hzero, sub_zero,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hh := clippedRadiusIntegral huv hv hd hd1
    (show 0 ≤ C*(v-u)^2 by positivity) (hi.sub intervalIntegrable_const) (by
      intro t ht
      have hSq : (t-u)^2 ≤ (v-u)^2 := by
        have htu : t-u ≤ v-u := sub_le_sub_right ht.2 u
        nlinarith only [sub_nonneg.mpr ht.1,sub_nonneg.mpr huv,
          mul_nonneg (sub_nonneg.mpr htu) (show 0 ≤ (v-u)+(t-u) by linarith only [ht.1,huv])]
      refine (hp t ht).trans ?_
      have hle := mul_le_mul_of_nonneg_right hSq
        (show 0 ≤ C*(|u|/|t|)^d by positivity)
      convert hle using 1 <;> ring)
  rw [he] at hh
  refine hh.trans_eq ?_
  rw [mul_assoc, mul_min_of_nonneg _ _ (sq_nonneg (v-u))]
  congr 1
  congr 1 <;> ring

end CriticalCollapse.RrChainA
