module

public import CriticalCollapse.Proofs.ExtOwnerA.LapseIntegral
public import CriticalCollapse.Proofs.ExtOwnerA.IntegratedSource
public import CriticalCollapse.Proofs.ExtOwnerB.Lapse

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE §2.4): the log-lapse source,
integrated in V, has its uniform positive u power. The top pure scalar
jet is used only in L1; there is no logarithmic loss as epsilon tends to 0. -/
theorem lapse_source_integral_bound {a b T Λ w A P Q : ℝ} {k i : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (_hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hi : i ≤ k-1)
    {u V : ℝ} (hu : u ∈ Icc a b) (hV : V ∈ Icc 0 T) (hx : 0 < |u|)
    (hΩ : ∀ t ∈ Icc 0 V,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[i] Ω) (u,t)| ≤ A*|u|^(((i:ℝ)+1)*w-1))
    (hdu : ∀ t ∈ Icc 0 V, ∀ j ≤ i,
      |partialU (Icc a b ×ˢ Icc 0 T) ((partialV (Icc a b ×ˢ Icc 0 T))^[j] φ) (u,t)| ≤
        Q*|u|^((j:ℝ)*w-1))
    (hpure : ∀ j : ℕ, 1 ≤ j → j ≤ i+1 →
      (∫ t in 0..V, |((partialV (Icc a b ×ˢ Icc 0 T))^[j] φ) (u,t)|) ≤
        P*V*|u|^((j:ℝ)*w)) :
    |∫ t in 0..V, ((partialV (Icc a b ×ˢ Icc 0 T))^[i]
      (Ode4.bn08LogSource Λ (Icc a b ×ˢ Icc 0 T) Ω φ)) (u,t)| ≤
      ((2:ℝ)^i*(2*Q)*P+|Λ|/2*A)*V*|u|^(((i:ℝ)+1)*w-1) := by
  have hk := hs.1
  let D := Icc a b ×ˢ Icc 0 T
  let X := fun t => ((partialV D)^[i] (Ode4.bn08LogSource Λ D Ω φ)) (u,t)
  let O := fun t => ((partialV D)^[i] Ω) (u,t)
  let F := fun t => X t-(Λ/2)*O t
  have hsub : ∀ t ∈ Icc 0 V, (u,t) ∈ D := fun t ht => ⟨hu,ht.1,ht.2.trans hV.2⟩
  have hXc : ContinuousOn X (Icc 0 V) :=
    (Calc.contDiffOn_iterate_partialV hs.2.1 i 0
      ((Bnc04b.auxiliarySources hs hr).2.1.of_le (by exact_mod_cast (show 0+i ≤ k-1 by omega)))).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsub
  have hOc : ContinuousOn O (Icc 0 V) :=
    (Calc.contDiffOn_iterate_partialV hs.2.1 i 0
      (hs.2.2.1.of_le (by exact_mod_cast (show 0+i ≤ k by omega)))).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsub
  have hFc : ContinuousOn F (Icc 0 V) := hXc.sub (continuousOn_const.mul hOc)
  have hf := integrated_scalar_source_bound i F
    (fun j t => ((partialV D)^[j] φ) (u,t)) (fun _ _ => 0)
    (fun j t => 2*partialU D ((partialV D)^[j] φ) (u,t)) (fun _ _ => 0)
    hx (show 0 ≤ 2*Q by positivity) (show (0:ℝ) ≤ 0 by norm_num) hV.1 hFc
    (by
      intro j _hj hjk
      exact (Calc.contDiffOn_iterate_partialV hs.2.1 j 0
        (hs.2.2.2.2.1.of_le (by exact_mod_cast (show 0+j ≤ k by omega)))).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn hsub)
    (by
      intro t ht j hj
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact (mul_le_mul_of_nonneg_left (hdu t ht j hj) (by norm_num)).trans_eq (by ring))
    (by intro t ht j hj hjk; simp; positivity)
    hpure (by intro t ht j hj; simp)
    (by
      intro t ht
      have he := lapse_source_convolution hab hT hs hi (hsub t ht)
      have he' : F t = -(∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*
          (partialU D ((partialV D)^[j] φ) (u,t)*((partialV D)^[i-j+1] φ) (u,t))) := by
        dsimp only [F,X,O,D]
        linarith [he]
      rw [he']
      simp only [zero_mul,add_zero]
      rw [mul_neg,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring)
  simp only [add_zero] at hf
  have hOi : |∫ t in 0..V, O t| ≤ A*V*|u|^(((i:ℝ)+1)*w-1) := by
    have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hV.1
      (hOc.abs.intervalIntegrable_of_Icc hV.1) intervalIntegrable_const hΩ
    have hn := intervalIntegral.norm_integral_le_integral_norm (f := O) (μ := MeasureTheory.volume) hV.1
    rw [Real.norm_eq_abs] at hn
    apply hn.trans
    convert hh using 1
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  have hiF : IntervalIntegrable F MeasureTheory.volume 0 V := hFc.intervalIntegrable_of_Icc hV.1
  have hiO : IntervalIntegrable O MeasureTheory.volume 0 V := hOc.intervalIntegrable_of_Icc hV.1
  have he : (∫ t in 0..V, X t) = (∫ t in 0..V, F t)+(Λ/2)*(∫ t in 0..V, O t) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hiF (hiO.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [F]
    ring
  change |∫ t in 0..V, X t| ≤ _
  rw [he]
  apply (abs_add_le _ _).trans
  have hpot := mul_le_mul_of_nonneg_left hOi (abs_nonneg (Λ/2))
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hpot
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE §2.4): once the actual
commuted source has its integrated V weight, integration in u gives I2.
The coefficient is independent of both bootstrap exponents and epsilon. -/
theorem lapse_increment_of_integrated_source {a b T Λ w K E : ℝ} {k i : ℕ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (hb : b < 0) (hT : 0 < T)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hw : 1 ≤ w)
    (hs : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ω r φ)
    (hr : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < r p) (hi : i ≤ k-1)
    (hsource : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |∫ t in 0..V, ((partialV (Icc a b ×ˢ Icc 0 T))^[i]
        (Ode4.bn08LogSource Λ (Icc a b ×ˢ Icc 0 T) Ω φ)) (u,t)| ≤
          K*V*|u|^(((i:ℝ)+1)*w-1))
    (hedge : ∀ V ∈ Icc 0 T,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (b,V)-
        ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (b,0)| ≤
          E*V*|b|^(((i:ℝ)+1)*w)) :
    ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T,
      |((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,V)-
        ((partialV (Icc a b ×ˢ Icc 0 T))^[i] (fun p => Real.log (Ω p))) (u,0)| ≤
          (E+K)*V*|u|^(((i:ℝ)+1)*w) := by
  intro u hu V hV
  have hk := hs.1
  let D := Icc a b ×ˢ Icc 0 T
  let l := fun p => Real.log (Ω p)
  let f := ((partialV D)^[i] l)
  let g := fun s => f (s,V)-f (s,0)
  let dg := fun s => partialU D f (s,V)-partialU D f (s,0)
  have hl : ContDiffOn ℝ k l D := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hreg : ContDiffOn ℝ 1 f D := Calc.contDiffOn_iterate_partialV hs.2.1 i 1
    (hl.of_le (by exact_mod_cast (show 1+i ≤ k by have := hs.1; omega)))
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
  have hzero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hd : ∀ s ∈ Icc u b, HasDerivWithinAt g (dg s) (Icc u b) s := by
    intro s hsu
    exact ((Calc.hasDerivWithinAt_slice_partialU hV
      (hreg.differentiableOn one_ne_zero (s,V) ⟨hsub hsu,hV⟩)).mono hsub).sub
      ((Calc.hasDerivWithinAt_slice_partialU hzero
        (hreg.differentiableOn one_ne_zero (s,0) ⟨hsub hsu,hzero⟩)).mono hsub)
  have hq : 1 ≤ ((i:ℝ)+1)*w := by have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i; nlinarith
  have hedge' : |g b| ≤ (E*V)*|u|^(((i:ℝ)+1)*w) := by
    apply (hedge V hV).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hE hV.1)
    apply Real.rpow_le_rpow (abs_nonneg b) _ (by linarith)
    rw [abs_of_neg hb,abs_of_neg (hu.2.trans_lt hb)]
    linarith [hu.2]
  have hh := ExtOwnerB.negative_transport_bound hu.2 hb hq (mul_nonneg hK hV.1) hd
    (by
      intro s hsu
      obtain ⟨_,hS,_,_,heS,_⟩ := Bnc04b.auxiliarySources hs hr
      dsimp only [dg,f]
      rw [mixed_increment_of_source hab hT hs.1 hl hS heS (by have := hs.1; omega) (hsub hsu) hV]
      exact hsource s (hsub hsu) V hV)
    hedge'
  convert hh using 1
  ring

end CriticalCollapse.ExtOwnerA
