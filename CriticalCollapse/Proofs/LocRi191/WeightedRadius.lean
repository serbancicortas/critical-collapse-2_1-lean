module

public import CriticalCollapse.Proofs.LocRi191.RadiusBounds
public import CriticalCollapse.Proofs.LocRi191.PowerIntegral

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set MeasureTheory DoubleNull CentreExt

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1123–1131):
the exact source-weight bound for the outgoing radius error at every point
of a compact centre triangle. The lapse bound is the preliminary comparison
with gamma_G; the endpoint radius controls all interior radii by the wave equation. -/
theorem improveA3_outgoing_weighted {D : Set (ℝ × ℝ)} {Λ u v d A : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hΛ : Λ ≤ 0) (huv : u < v) (hv : v < 0) (hd : 0 ≤ d) (hA : 0 ≤ A)
    (hsub : centreTriangle u v ⊆ D)
    (hr : ∀ p ∈ centreTriangle u v, 0 ≤ r p)
    (hc : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2))
    (hΩ : ∀ p ∈ centreTriangle u v, Ω p ≤ A*(|p.1|/|p.2|)^d) :
    ∀ p ∈ centreTriangle u v, |partialV D r p-1/2| ≤
      (|Λ| *A/2)*r (u,v)*(p.2-p.1)*(|p.1|/|p.2|)^d := by
  have hm := improveA3_radius_monotonicity hs hΛ huv hsub hr hc
  intro p hp
  have hseg : ∀ s ∈ Icc p.1 p.2, (s,p.2) ∈ centreTriangle u v :=
    fun s hs => ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩
  have hi := improveA3_partialV_identity (u := p.1) hs
    (by simpa only [uIcc_of_le hp.2.1] using (fun s hs => hsub (hseg s hs)))
    (hc p.2 ⟨hp.1.trans hp.2.1,hp.2.2⟩).2.1
  have hbound : ∀ s ∈ Icc p.1 p.2,
      |Ω (s,p.2)*r (s,p.2)| ≤ A*(|p.1|/|p.2|)^d*r (u,v) := by
    intro s hsI
    have hsT := hseg s hsI
    have hpv : p.2 < 0 := hp.2.2.trans_lt hv
    have hps : s < 0 := hsI.2.trans_lt hpv
    have hpu : p.1 < 0 := hp.2.1.trans_lt hpv
    have hrat : |s|/|p.2| ≤ |p.1|/|p.2| := by
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      rw [abs_of_neg hps,abs_of_neg hpu]
      linarith [hsI.1]
    have hpow := Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (abs_nonneg _)) hrat hd
    rw [abs_mul,abs_of_pos (hs.2.2.2.2.2.1 _ (hsub hsT)),abs_of_nonneg (hr _ hsT)]
    have hΩp := (hΩ _ hsT).trans (mul_le_mul_of_nonneg_left hpow hA)
    exact mul_le_mul hΩp (hm.2.1 _ hsT) (hr _ hsT) (mul_nonneg hA (Real.rpow_nonneg (by positivity) d))
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := p.1) (b := p.2) (f := fun s => Ω (s,p.2)*r (s,p.2))
    (C := A*(|p.1|/|p.2|)^d*r (u,v)) (by
      intro s hsI
      rw [uIoc_of_le hp.2.1] at hsI
      simpa only [Real.norm_eq_abs] using hbound s ⟨hsI.1.le,hsI.2⟩)
  rw [hi,abs_mul,abs_neg,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ |Λ|/2 by positivity)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp.2.1)] at hh
  exact hh.trans_eq (by ring)

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1130):
the incoming error has both source weights. The power-integral estimate
is used only for d<1; no bound degenerating with the point is assumed. -/
theorem improveA3_incoming_weighted {D : Set (ℝ × ℝ)} {Λ u v d A : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hΛ : Λ ≤ 0) (huv : u < v) (hv : v < 0) (hd : 0 ≤ d) (hd1 : d < 1) (hA : 0 ≤ A)
    (hsub : centreTriangle u v ⊆ D)
    (hr : ∀ p ∈ centreTriangle u v, 0 ≤ r p)
    (hc : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2))
    (hΩ : ∀ p ∈ centreTriangle u v, Ω p ≤ A*(|p.1|/|p.2|)^d) :
    |partialU D r (u,v)+1/2| ≤ (|Λ| *A)*
      min (r (u,v)^2*(|u|/|v|)^d) (r (u,v)*|u|/(1-d)) := by
  have hm := improveA3_radius_monotonicity hs hΛ huv hsub hr hc
  have hseg : ∀ t ∈ Icc u v, (u,t) ∈ centreTriangle u v := fun t ht => ⟨le_rfl,ht⟩
  have hcl : ∀ t ∈ Icc u v, (u,t) ∈ closure (interior D) := fun t ht =>
    closure_mono (interior_mono hsub) (mem_closure_interior_centreTriangle huv (hseg t ht))
  have hi := improveA3_partialU_identity (u := u) (v := v) hs
    (by simpa only [uIcc_of_le huv.le] using (fun t ht => hsub (hseg t ht)))
    (by simpa only [uIcc_of_le huv.le] using hcl) (hc u ⟨le_rfl,huv.le⟩).2.2
  have hk : ContinuousOn (fun t => (|u|/|t|)^d) (Icc u v) :=
    (continuousOn_const.div continuousOn_id.abs (fun t ht =>
      (abs_pos.mpr (ne_of_lt (ht.2.trans_lt hv))).ne')).rpow_const (fun _ _ => Or.inr hd)
  have hg : ContinuousOn (fun t => Ω (u,t)*r (u,t)) (Icc u v) :=
    (hs.2.2.1.continuousOn.mul hs.2.2.2.1.continuousOn).comp
      (by fun_prop) (fun t ht => hsub (hseg t ht))
  have hn : 0 ≤ ∫ t in u..v, Ω (u,t)*r (u,t) :=
    intervalIntegral.integral_nonneg huv.le (fun t ht =>
      mul_nonneg (hs.2.2.2.2.2.1 _ (hsub (hseg t ht))).le (hr _ (hseg t ht)))
  have hbound : (∫ t in u..v, Ω (u,t)*r (u,t)) ≤
      A*r (u,v)*∫ t in u..v, (|u|/|t|)^d := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on huv.le (hg.intervalIntegrable_of_Icc huv.le)
      ((hk.const_mul _).intervalIntegrable_of_Icc huv.le)
    intro t ht
    have hp := hseg t ht
    have hh := mul_le_mul (hΩ _ hp) (hm.2.1 _ hp) (hr _ hp)
      (mul_nonneg hA (Real.rpow_nonneg (by positivity) d))
    dsimp only at hh ⊢
    nlinarith [hh]
  have hpow : (∫ t in u..v, (|u|/|t|)^d) ≤ (v-u)*(|u|/|v|)^d := by
    have hi' := intervalIntegral.integral_mono_on (μ := volume)
      (g := fun _ => (|u|/|v|)^d) huv.le (hk.intervalIntegrable_of_Icc huv.le)
      intervalIntegrable_const (fun t ht => ?_)
    · simpa only [intervalIntegral.integral_const,smul_eq_mul] using hi'
    · apply Real.rpow_le_rpow (by positivity) _ hd
      apply div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hv.ne) _
      rw [abs_of_neg (ht.2.trans_lt hv),abs_of_neg hv]
      linarith [ht.2]
  have hpint := improveA3_power_integral huv.le hv hd1
  have hrad : 0 ≤ r (u,v) := hr _ ⟨le_rfl,huv.le,le_rfl⟩
  have hcoef : 0 ≤ |Λ| *A/2 := by positivity
  have habs : |partialU D r (u,v)+1/2| =
      (|Λ|/2)*(∫ t in u..v, Ω (u,t)*r (u,t)) := by
    rw [hi,abs_mul,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_of_nonneg hn]
  have hb := mul_le_mul_of_nonneg_left hbound (show 0 ≤ |Λ|/2 by positivity)
  rw [← habs] at hb
  rw [mul_min_of_nonneg _ _ (mul_nonneg (abs_nonneg Λ) hA)]
  apply le_min
  · have hx := mul_le_mul_of_nonneg_left hpow (mul_nonneg hcoef hrad)
    have hl : v-u ≤ 2*r (u,v) := by linarith [hm.2.2]
    have hw : 0 ≤ (|u|/|v|)^d := Real.rpow_nonneg (by positivity) d
    have hh := mul_le_mul_of_nonneg_left hl (mul_nonneg (mul_nonneg hcoef hrad) hw)
    nlinarith [hx,hh,hb]
  · have hx := mul_le_mul_of_nonneg_left hpint (mul_nonneg hcoef hrad)
    have hden : 0 < 1-d := by linarith
    have hn' : 0 ≤ (|Λ| *A/2)*r (u,v)*|u|/(1-d) := by positivity
    ring_nf at hx hb hn' ⊢
    linarith

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1131):
the radius error gains one further factor of r after integration, and its
second weight uses the same subcritical power integral as the incoming error. -/
theorem improveA3_radius_weighted {D : Set (ℝ × ℝ)} {Λ u v d A : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hΛ : Λ ≤ 0) (huv : u < v) (hv : v < 0) (hd : 0 ≤ d) (hd1 : d < 1) (hA : 0 ≤ A)
    (hsub : centreTriangle u v ⊆ D)
    (hr : ∀ p ∈ centreTriangle u v, 0 ≤ r p)
    (hc : ∀ t ∈ Icc u v, r (t,t) = 0 ∧ partialV D r (t,t) = 1/2 ∧
      partialU D r (t,t) = -(1/2))
    (hΩ : ∀ p ∈ centreTriangle u v, Ω p ≤ A*(|p.1|/|p.2|)^d) :
    |r (u,v)-(v-u)/2| ≤ (2*|Λ| *A)*r (u,v)^3*(|u|/|v|)^d ∧
      |r (u,v)-(v-u)/2| ≤ (|Λ| *A)*r (u,v)^2*|u|/(1-d) := by
  have hm := improveA3_radius_monotonicity hs hΛ huv hsub hr hc
  have ho := improveA3_outgoing_weighted hs hΛ huv hv hd hA hsub hr hc hΩ
  let N := |Λ| *A/2
  let R := r (u,v)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hR : 0 ≤ R := hr _ ⟨le_rfl,huv.le,le_rfl⟩
  have hL : v-u ≤ 2*R := by linarith [hm.2.2]
  have hseg : ∀ t ∈ Icc u v, (u,t) ∈ centreTriangle u v := fun t ht => ⟨le_rfl,ht⟩
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hvC := (contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn
  have hvi : IntervalIntegrable (fun t => partialV D r (u,t)) volume u v :=
    (hvC.comp (by fun_prop) (fun t ht => hsub (hseg t ht))).intervalIntegrable_of_Icc huv.le
  have hrec : (∫ t in u..v, partialV D r (u,t)-1/2) = r (u,v)-(v-u)/2 := by
    rw [intervalIntegral.integral_sub hvi intervalIntegrable_const,
      Energy2.integral_partialV_segment (a := u) (b := v) (u := u) hs.2.1
        (hr2.of_le (by norm_num))
        (by simpa only [uIcc_of_le huv.le] using (fun t ht => hsub (hseg t ht))),
      (hc u ⟨le_rfl,huv.le⟩).1,sub_zero,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hk : ContinuousOn (fun t => (|u|/|t|)^d) (Icc u v) :=
    (continuousOn_const.div continuousOn_id.abs (fun t ht =>
      (abs_pos.mpr (ne_of_lt (ht.2.trans_lt hv))).ne')).rpow_const (fun _ _ => Or.inr hd)
  have hpow : ∀ t ∈ Icc u v, (|u|/|t|)^d ≤ (|u|/|v|)^d := by
    intro t ht
    apply Real.rpow_le_rpow (by positivity) _ hd
    apply div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hv.ne) _
    rw [abs_of_neg (ht.2.trans_lt hv),abs_of_neg hv]
    linarith [ht.2]
  have hpoint : ∀ t ∈ Icc u v, |partialV D r (u,t)-1/2| ≤ 2*N*R^2*(|u|/|t|)^d := by
    intro t ht
    have hh := ho (u,t) (hseg t ht)
    have hlt : t-u ≤ 2*R := by linarith [ht.2,hL]
    have hmul := mul_le_mul_of_nonneg_left hlt
      (mul_nonneg (mul_nonneg hN hR) (Real.rpow_nonneg (show 0 ≤ |u|/|t| by positivity) d))
    dsimp only at hh
    dsimp only [N,R] at hmul ⊢
    nlinarith [hh]
  constructor
  · have hconst : ∀ t ∈ Icc u v,
        |partialV D r (u,t)-1/2| ≤ N*R*(v-u)*(|u|/|v|)^d := by
      intro t ht
      have hh := ho (u,t) (hseg t ht)
      have hgap : t-u ≤ v-u := by linarith [ht.2]
      have hp := hpow t ht
      have hn := mul_le_mul hgap hp (Real.rpow_nonneg (by positivity) d) (sub_nonneg.mpr huv.le)
      have hn' := mul_le_mul_of_nonneg_left hn (mul_nonneg hN hR)
      dsimp only at hh
      dsimp only [N,R] at hn' ⊢
      nlinarith [hh]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u) (b := v) (f := fun t => partialV D r (u,t)-1/2)
      (C := N*R*(v-u)*(|u|/|v|)^d) (by
        intro t ht
        rw [uIoc_of_le huv.le] at ht
        simpa only [Real.norm_eq_abs] using hconst t ⟨ht.1.le,ht.2⟩)
    rw [hrec] at hi
    simp only [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr huv)] at hi
    have hsq : (v-u)^2 ≤ 4*R^2 := by nlinarith [hL]
    have hmul := mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (mul_nonneg hN hR) (Real.rpow_nonneg (show 0 ≤ |u|/|v| by positivity) d))
    dsimp only [N,R] at hi hmul ⊢
    nlinarith [hi,hmul]
  · have hInt := intervalIntegral.integral_mono_on huv.le
      ((hvi.sub intervalIntegrable_const).abs)
      ((hk.const_mul (2*N*R^2)).intervalIntegrable_of_Icc huv.le) hpoint
    rw [intervalIntegral.integral_const_mul] at hInt
    have hAbs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) huv.le
      (f := fun t => partialV D r (u,t)-1/2)
    rw [hrec] at hAbs
    have hp := mul_le_mul_of_nonneg_left (improveA3_power_integral huv.le hv hd1)
      (show 0 ≤ 2*N*R^2 by positivity)
    dsimp only [N,R] at hInt hp
    have hbound := hAbs.trans (hInt.trans hp)
    convert hbound using 1; ring

end CriticalCollapse.LocRi191
