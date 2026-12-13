module

public import CriticalCollapse.Proofs.CtxHol.System
public import CriticalCollapse.Proofs.Ext.Gronwall

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set MeasureTheory

/-- Graph node P53G-CONV, higher pure-u error propagation
(P52-GAPS L263–266): the commuted wave equation with common incoming
jets and an affine highest-error source gives the same error factor
after Gronwall on the full V interval. The top mixed derivative is
derived from the wave equation, with no extra classical derivative. -/
theorem p53gConv_higher_pure_error {n : ℕ} (hn : 1 ≤ n)
    {a b T M ρ : ℝ} (hab : a < b) (hT : 0 < T) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (n+1:ℕ) f (Icc a b ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ n H (Icc a b ×ˢ Icc 0 T))
    (heq : EqOn (partialU (Icc a b ×ˢ Icc 0 T) (partialV (Icc a b ×ˢ Icc 0 T) f))
      H (Icc a b ×ˢ Icc 0 T))
    (hzero : ∀ u ∈ Icc a b, f (u,0)=0)
    (hbound : ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      |((partialU (Icc a b ×ˢ Icc 0 T))^[n] H) p| ≤
        M*(|((partialU (Icc a b ×ˢ Icc 0 T))^[n+1] f) p|+ρ)) :
    ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      |((partialU (Icc a b ×ˢ Icc 0 T))^[n+1] f) p| ≤ (M*T*Real.exp (M*T))*ρ := by
  let D := Icc a b ×ˢ Icc 0 T
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have htrans := CtxHol.ctxHol_wave_transportU hab.ne hT.ne
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hf)
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using
      hf.of_le (by exact_mod_cast (show 2 ≤ n+1 by omega)))
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hH)
    (by simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using heq)
  simp only [uIcc_of_le hab.le,uIcc_of_le hT.le] at htrans
  have hjc : ContinuousOn ((partialU D)^[n+1] f) D :=
    (GGGou2.contDiffOn_iterate_partialU hD (n+1) 0
      (by simpa only [Nat.zero_add] using hf)).continuousOn
  intro p hp
  let y := fun t => ((partialU D)^[n+1] f) (p.1,t)
  let G := fun t => ((partialU D)^[n] H) (p.1,t)
  have hy : ContinuousOn y (Icc 0 T) := hjc.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hp.1,ht⟩)
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : y t=∫ s in 0..t, G s := by
    have h0 : iteratedDerivWithin (n+1) (fun s => f (s,0)) (Icc a b) p.1=0 := by
      rw [iteratedDerivWithin_congr (show EqOn (fun s => f (s,0)) (fun _ => (0:ℝ))
        (Icc a b) from hzero) hp.1]
      simp
    simpa only [h0,zero_add] using htrans (p.1,t) ⟨hp.1,ht⟩
  have hind : ∀ t ∈ Icc 0 T, |y t| ≤ M*ρ*T+∫ s in 0..t, M*|y s| := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hc : ContinuousOn (fun s => M*|y s|+M*ρ) (Icc 0 t) :=
      ((continuousOn_const.mul hy.abs).add continuousOn_const).mono hsub
    have hb := intervalIntegral.norm_integral_le_of_norm_le (f := G) ht.1
      (Filter.Eventually.of_forall (fun s hs => by
        have hh := hbound (p.1,s) ⟨hp.1,hsub ⟨hs.1.le,hs.2⟩⟩
        simpa only [G,y,D,Real.norm_eq_abs,mul_add] using hh))
      (hc.intervalIntegrable_of_Icc (μ := volume) ht.1)
    have hm : IntervalIntegrable (fun s => M*|y s|) volume 0 t :=
      ((continuousOn_const.mul hy.abs).mono hsub).intervalIntegrable_of_Icc (μ := volume) ht.1
    rw [intervalIntegral.integral_add hm intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hb
    rw [hi t ht]
    simp only [Real.norm_eq_abs] at hb
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hM hρ)]
  have hg := Ext.gronwall_integral_const hy.abs hM hind
  have hb := hg p.2 hp.2
  have hexp : Real.exp (M*(p.2-0)) ≤ Real.exp (M*T) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hp.2.2 hM])
  exact hb.trans (by
    have hh := mul_le_mul_of_nonneg_left hexp (show 0 ≤ M*ρ*T by positivity)
    nlinarith only [hh])

end CriticalCollapse.C3Fwd
