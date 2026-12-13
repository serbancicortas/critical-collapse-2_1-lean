module

public import CriticalCollapse.Proofs.P5a288.Pointwise

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi
(source L2137–2140): the outgoing squared flux gives an L1 bound without
a pointwise hypothesis on the highest normal scalar derivative. -/
theorem integral_abs_bound_of_flux {q : ℝ → ℝ} {V C W : ℝ}
    (hV : V ∈ Icc 0 1) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hq : ContinuousOn q (Icc 0 V))
    (hflux : (∫ t in 0..V, (q t)^2) ≤ C*V^2*W^2) :
    (∫ t in 0..V, |q t|) ≤ (C+1)*V*W := by
  have hcs := P5a288.integral_sq_le_length_mul_integral_sq hV.1 hq.abs
  simp only [sq_abs] at hcs
  have hv2 : V*V^2 ≤ V^2 := by simpa using mul_le_mul_of_nonneg_right hV.2 (sq_nonneg V)
  have hcoef : C ≤ (C+1)^2 := by nlinarith
  have hbound : (∫ t in 0..V, |q t|)^2 ≤ ((C+1)*V*W)^2 := by
    calc
      _ ≤ V*(C*V^2*W^2) := hcs.trans (mul_le_mul_of_nonneg_left hflux hV.1)
      _ ≤ C*V^2*W^2 := by nlinarith [mul_le_mul_of_nonneg_right hv2 (mul_nonneg hC (sq_nonneg W))]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg V) (sq_nonneg W))]
  have hprod : 0 ≤ (C+1)*V*W := mul_nonneg (mul_nonneg (by linarith) hV.1) hW
  nlinarith

/-- Graph node P:main-proposition-auxiliary-exterior-region#pointwise-du-phi
(source L2137–2140): every pure scalar jet through k has its required
integrated weight from the Taylor coefficients and the A4 outgoing flux.
In particular this includes the top jet, which is only C0 in V. -/
theorem scalar_pure_integral_of_taylor_flux {a b T w C_H C : ℝ} {k : ℕ}
    {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (c : ℕ → ℝ → ℝ)
    (hT1 : T ≤ 1) (hw : 0 ≤ w) (hCH : 0 ≤ C_H) (hC : 0 ≤ C)
    (hD : UniqueDiffOn ℝ D) (hDI : D ⊆ Icc a b ×ˢ (univ : Set ℝ))
    (hrect : Icc a b ×ˢ Icc 0 T ⊆ D)
    (hφ : ContDiffOn ℝ k φ D)
    (hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a b))
    (hcoef : ∀ u ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      |c j u| ≤ C_H*|u|^((j:ℝ)*w))
    (hflux : ∀ u ∈ Icc a b, ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      (∫ t in 0..V, (((partialV D)^[i+1]
        (fun p => φ p-Ren227.taylorVPart k c 0 p)) (u,t))^2) ≤
          C*V^2*|u|^(2*((i:ℝ)+1)*w)) :
    ∀ u ∈ Icc a b, 0 < |u| → |u| ≤ 1 → ∀ V ∈ Icc 0 T,
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      (∫ t in 0..V, |((partialV D)^[j] φ) (u,t)|) ≤
        ((k+1)*C_H+C+1)*V*|u|^((j:ℝ)*w) := by
  intro u hu hx hx1 V hV j hj hjk
  let P := Ode.taylorPoly k (fun j => c j u)
  let q := fun t => ((partialV D)^[j] φ) (u,t)-iteratedDeriv j P t
  have hsub : ∀ t ∈ Icc 0 V, (u,t) ∈ D :=
    fun t ht => hrect ⟨hu,ht.1,ht.2.trans hV.2⟩
  have hjc : ContinuousOn (fun t => ((partialV D)^[j] φ) (u,t)) (Icc 0 V) :=
    (Calc.contDiffOn_iterate_partialV hD j 0
      (hφ.of_le (by exact_mod_cast (show 0+j ≤ k by omega)))).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hsub
  have hPc : Continuous (iteratedDeriv j P) :=
    ((Ode.contDiff_taylorPoly k (fun j => c j u)).continuous_iteratedDeriv j (by simp))
  have hqc : ContinuousOn q (Icc 0 V) := hjc.sub hPc.continuousOn
  have hqflux : (∫ t in 0..V, (q t)^2) ≤ C*V^2*(|u|^((j:ℝ)*w))^2 := by
    have hh := hflux u hu V hV (j-1) (by omega)
    have hj' : j-1+1 = j := by omega
    have hjc' : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj'
    rw [hj',hjc'] at hh
    have he : (∫ t in 0..V, (((partialV D)^[j]
        (fun p => φ p-Ren227.taylorVPart k c 0 p)) (u,t))^2) =
        ∫ t in 0..V, (q t)^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hV.1] at ht
      dsimp only
      rw [Ren227.iterate_partialV_sub_taylor hDI hD hφ c hc hjk (hsub t ht)]
      dsimp only
      rw [Ren227.taylorVPart_eq]
    rw [he] at hh
    convert hh using 1
    rw [← Real.rpow_mul_natCast hx.le]
    congr 2
    ring
  have hqi := integral_abs_bound_of_flux ⟨hV.1,hV.2.trans hT1⟩ hC
    (Real.rpow_nonneg hx.le _) hqc hqflux
  have hpt : ∀ t ∈ Icc 0 V, |iteratedDeriv j P t| ≤
      (k+1)*C_H*|u|^((j:ℝ)*w) := by
    intro t ht
    exact P52gData.iteratedTaylor_bound k (fun j => c j u) hj hx hx1 hw hCH
      (hcoef u hu) ⟨ht.1,ht.2.trans (hV.2.trans hT1)⟩
  have hpi : (∫ t in 0..V, |iteratedDeriv j P t|) ≤
      ((k+1)*C_H*|u|^((j:ℝ)*w))*V := by
    have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hV.1
      (hPc.abs.intervalIntegrable 0 V) intervalIntegrable_const hpt
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm V] using hh
  have ht : (∫ t in 0..V, |((partialV D)^[j] φ) (u,t)|) ≤
      (∫ t in 0..V, |q t|)+(∫ t in 0..V, |iteratedDeriv j P t|) := by
    rw [← intervalIntegral.integral_add
      (hqc.abs.intervalIntegrable_of_Icc hV.1) (hPc.abs.intervalIntegrable 0 V)]
    apply intervalIntegral.integral_mono_on hV.1
      (hjc.abs.intervalIntegrable_of_Icc hV.1)
      ((hqc.abs.intervalIntegrable_of_Icc hV.1).add (hPc.abs.intervalIntegrable 0 V))
    intro t ht
    simpa only [q,sub_add_cancel] using abs_add_le (q t) (iteratedDeriv j P t)
  nlinarith

end CriticalCollapse.ExtOwnerA
