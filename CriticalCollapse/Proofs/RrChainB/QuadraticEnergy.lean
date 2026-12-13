module

public import CriticalCollapse.Proofs.RrChainB.DeltaEnergy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): a function
and its first derivative vanishing at the centre have the source quadratic
Taylor bound. Both derivatives are within the closed interval. -/
theorem rr63Dc2I2_quadraticTaylor {f f1 f2 : ℝ → ℝ} {a b K : ℝ}
    (hab : a < b)
    (hd1 : ∀ t ∈ Icc a b, HasDerivWithinAt f (f1 t) (Icc a b) t)
    (hd2 : ∀ t ∈ Icc a b, HasDerivWithinAt f1 (f2 t) (Icc a b) t)
    (hz : f a = 0) (hz1 : f1 a = 0)
    (hK : ∀ t ∈ Icc a b, |f2 t| ≤ K) :
    ∀ x ∈ Icc a b, |f x| ≤ K*(x-a)^2/2 := by
  have hline : ∀ t ∈ Icc a b, |f1 t| ≤ K*(t-a) := by
    intro t ht
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd2
      (fun t ht => by simpa only [Real.norm_eq_abs] using hK t ht)
      (convex_Icc a b) (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩) ht
    simpa only [hz1,sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] using H
  have hc1 : ContinuousOn f1 (Icc a b) := fun t ht => (hd2 t ht).continuousWithinAt
  intro x hx
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hi : IntervalIntegrable f1 volume a x := (hc1.mono hsub).intervalIntegrable_of_Icc hx.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (fun t ht => (hd1 t (hsub ht)).continuousWithinAt.mono hsub)
    (fun t ht => (hd1 t (hsub ⟨ht.1.le,ht.2.le⟩)).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hx.2))) hi
  rw [hz,sub_zero] at hFTC
  have hm := intervalIntegral.integral_mono_on hx.1 hi.abs
    (show IntervalIntegrable (fun t => K*(t-a)) volume a x from
      (by fun_prop : Continuous (fun t : ℝ => K*(t-a))).intervalIntegrable _ _)
    (fun t ht => hline t (hsub ht))
  have hInt : (∫ t in a..x, K*(t-a)) = K*(x-a)^2/2 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right (fun t : ℝ => t) a]
    simp only [integral_id,sub_self]
    ring
  calc
    |f x| = |∫ t in a..x, f1 t| := congrArg abs hFTC.symm
    _ ≤ ∫ t in a..x, |f1 t| := intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ K*(x-a)^2/2 := hm.trans_eq hInt

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): the two
quadratic first-jet Taylor bounds integrate to the exact fifth-power
energy bound K squared times (v-u) to the fifth divided by ten. -/
theorem rr63Dc2I2_fifthPowerEnergy {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u v uE K : ℝ} (huv : u ≤ v) (huE : u ≤ uE)
    (hA : ContinuousOn (fun t => partialV D f (u,t)) (Icc u v))
    (hB : ContinuousOn (fun t => partialU D f (t,v)) (Icc u (min v uE)))
    (hTA : ∀ t ∈ Icc u v, |partialV D f (u,t)| ≤ K/2*(t-u)^2)
    (hTB : ∀ t ∈ Icc u (min v uE), |partialU D f (t,v)| ≤ K/2*(v-t)^2) :
    deltaEnergy D f uE (u,v) ≤ K^2/10*(v-u)^5 := by
  have hmin : u ≤ min v uE := le_min huv huE
  have hAc : Continuous (fun t : ℝ => K^2/4*(t-u)^4) := by fun_prop
  have hBc : Continuous (fun t : ℝ => K^2/4*(v-t)^4) := by fun_prop
  have hsqA (t : ℝ) (ht : t ∈ Icc u v) :
      (partialV D f (u,t))^2 ≤ K^2/4*(t-u)^4 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (hTA t ht) 2
    norm_num [sq_abs,div_pow,mul_pow,← pow_mul] at H ⊢
    exact H
  have hsqB (t : ℝ) (ht : t ∈ Icc u (min v uE)) :
      (partialU D f (t,v))^2 ≤ K^2/4*(v-t)^4 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (hTB t ht) 2
    norm_num [sq_abs,div_pow,mul_pow,← pow_mul] at H ⊢
    exact H
  have hAcInt : IntervalIntegrable (fun t => K^2/4*(t-u)^4) volume u v := hAc.intervalIntegrable _ _
  have hBcInt : IntervalIntegrable (fun t => K^2/4*(v-t)^4) volume u (min v uE) := hBc.intervalIntegrable _ _
  have hBfull : IntervalIntegrable (fun t => K^2/4*(v-t)^4) volume u v := hBc.intervalIntegrable _ _
  have HA := intervalIntegral.integral_mono_on huv
    ((hA.pow 2).intervalIntegrable_of_Icc huv) hAcInt hsqA
  have HB := intervalIntegral.integral_mono_on hmin
    ((hB.pow 2).intervalIntegrable_of_Icc hmin) hBcInt hsqB
  have HB' : (∫ t in u..min v uE, K^2/4*(v-t)^4) ≤
      ∫ t in u..v, K^2/4*(v-t)^4 := by
    exact intervalIntegral.integral_mono_interval le_rfl hmin (min_le_left _ _)
      (Filter.Eventually.of_forall (fun _ => by positivity)) hBfull
  have hIA : (∫ t in u..v, K^2/4*(t-u)^4) = K^2/20*(v-u)^5 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t : ℝ => t^4) u]
    norm_num [integral_pow]
    ring
  have hIB : (∫ t in u..v, K^2/4*(v-t)^4) = K^2/20*(v-u)^5 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^4) v]
    norm_num [integral_pow]
    ring
  dsimp [deltaEnergy]
  simp only [Pi.pow_apply] at HA HB
  rw [hIA] at HA
  rw [hIB] at HB'
  linarith only [HA,HB,HB']

/-- Graph node RR-63-DC2-I2, Lemma Q (RR-63D-C2 §2.3): a fifth-power
Taylor majorant and a strictly positive lower weight bound make the actual
normalized-energy set bounded above. The majorant C may depend on the
solution and compact domain; this is qualitative finiteness only. -/
theorem rr63Dc2I2_normalizedEnergy_bddAbove {S : Set (ℝ × ℝ)}
    {R Z E : ℝ × ℝ → ℝ} {C eps Z0 : ℝ} (hC : 0 ≤ C) (he : 0 < eps) (hZ0 : 0 < Z0)
    (hR : ∀ p ∈ S, 0 < R p) (hZ : ∀ p ∈ S, Z0 ≤ Z p)
    (hE : ∀ p ∈ S, E p ≤ C*(R p)^5) :
    BddAbove ((fun p => E p/(eps^2*(R p)^5*(Z p)^2)) '' S) := by
  refine ⟨C/(eps^2*Z0^2),?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have hr := hR p hp
  have hz := hZ p hp
  have hzpos : 0 < Z p := hZ0.trans_le hz
  calc
    E p/(eps^2*(R p)^5*(Z p)^2) ≤ (C*(R p)^5)/(eps^2*(R p)^5*(Z p)^2) := by
      exact div_le_div_of_nonneg_right (hE p hp) (by positivity)
    _ = C/(eps^2*(Z p)^2) := by field_simp
    _ ≤ C/(eps^2*Z0^2) := by gcongr

end CriticalCollapse.RrChainB
