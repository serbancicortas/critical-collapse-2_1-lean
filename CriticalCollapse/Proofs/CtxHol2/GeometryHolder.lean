module

public import CriticalCollapse.Proofs.CtxHol2.GeometryJet

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass

/-- Graph node CTX-HOL: the log lapse forcing
has a bounded sup and a Holder bound linear in the first scalar Holder bound.
Its uniform constant is fixed before all fields and exponents. -/
theorem ctxHol_omegaForcing_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ M : ℝ, 0 < M ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ H : ℝ, 0 ≤ H →
    (∀ p ∈ Q, ∀ q ∈ Q,
      |partialU Q φ p-partialU Q φ q| ≤ H*zDist p q^γ ∧
      |partialV Q φ p-partialV Q φ q| ≤ H*zDist p q^γ) →
      (∀ p ∈ Q, |omegaForcing Λ Q Ω2 φ p| ≤ M) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, |omegaForcing Λ Q Ω2 φ p-omegaForcing Λ Q Ω2 φ q| ≤
        M*(1+2*|k|+2*k^2+H)*zDist p q^γ) := by
  obtain ⟨A,hA,hAb,hAl⟩ := ctxHol_scalarJet_uniform geometryOmegaValue ctxHol_geometryValues_smooth.1 r₀ k hr₀
  refine ⟨1+A,by positivity,?_⟩
  intro Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ
  dsimp only
  intro hsol hb H hH hφ
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let J := fun p => (![r p,Ω2 p,partialU Q φ p,partialV Q φ p,0,0,Λ] : ScalarJet)
  let D := 1+2*|k|+2*k^2+H
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hK : |k|=k := abs_of_nonneg hk
  have hJ : ∀ p ∈ Q, J p ∈ scalarJetBox r₀ k := by
    intro p hp
    obtain ⟨hΩ,hr,hφ,_,_,_⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
    exact ctxHol_jet7_mem hk (hb.2.2.1 p hp) hr hΩ hφ.1 hφ.2
      (by simpa only [abs_zero] using hk) (by simpa only [abs_zero] using hk) hb.2.1
  have hvalue (p : ℝ × ℝ) : geometryOmegaValue (J p)=omegaForcing Λ Q Ω2 φ p := rfl
  constructor
  · intro p hp
    have hh := hAb _ (hJ p hp)
    rw [hvalue,Real.norm_eq_abs] at hh
    linarith
  · intro p hp q hq
    have hd : 0 ≤ zDist p q^γ := Real.rpow_nonneg (zDist_nonneg _ _) _
    have hc1 : 2*k ≤ D := by dsimp [D]; rw [hK]; nlinarith [sq_nonneg k]
    have hc2 : 2*k^2 ≤ D := by dsimp [D]; linarith [abs_nonneg k]
    have hcH : H ≤ D := by dsimp [D]; nlinarith [abs_nonneg k,sq_nonneg k]
    have hlo := ctxHol_low_holder_pairs hu hv huLen hvLen hγ0 hγ1 hsol hb p hp q hq
    have hzero : |(0:ℝ)-0| ≤ D*zDist p q^γ := by simp only [sub_self,abs_zero]; positivity
    have hjpair : ‖J p-J q‖ ≤ D*zDist p q^γ := by
      apply ctxHol_jet7_pair (mul_nonneg hD hd)
      · exact hlo.1.trans (mul_le_mul_of_nonneg_right hc1 hd)
      · exact hlo.2.1.trans (mul_le_mul_of_nonneg_right hc2 hd)
      · exact (hφ p hp q hq).1.trans (mul_le_mul_of_nonneg_right hcH hd)
      · exact (hφ p hp q hq).2.trans (mul_le_mul_of_nonneg_right hcH hd)
      · exact hzero
      · exact hzero
      · simpa only [sub_self,abs_zero] using (mul_nonneg hD hd)
    have hh := (hAl _ (hJ p hp) _ (hJ q hq)).trans (mul_le_mul_of_nonneg_left hjpair hA)
    rw [hvalue,hvalue,Real.norm_eq_abs] at hh
    calc _ ≤ A*(D*zDist p q^γ) := hh
         _ ≤ (1+A)*D*zDist p q^γ := by nlinarith [mul_nonneg hD hd]

/-- Graph node CTX-HOL: the first
radius forcing polynomial is bounded and Holder with a constant linear in the
log lapse derivative Holder bound. The parameters w,z represent either direction;
all their inputs are discharged by source low-order bounds in the node assembly. -/
theorem ctxHol_radiusFirst_holder_parameters (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ M : ℝ, 0 < M ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ w z : ℝ × ℝ → ℝ, ∀ H : ℝ, 0 ≤ H →
    (∀ p ∈ Q, |w p| ≤ k ∧ |z p| ≤ k) →
    (∀ p ∈ Q, ∀ q ∈ Q, |w p-w q| ≤ H*zDist p q^γ ∧ |z p-z q| ≤ (2*k)*zDist p q^γ) →
    let F := fun p => Λ/2*Ω2 p*(w p*r p+z p);
      (∀ p ∈ Q, |F p| ≤ M) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, |F p-F q| ≤ M*(1+2*|k|+2*k^2+H)*zDist p q^γ) := by
  obtain ⟨A,hA,hAb,hAl⟩ := ctxHol_scalarJet_uniform geometryRadiusFirstValue ctxHol_geometryValues_smooth.2.1 r₀ k hr₀
  refine ⟨1+A,by positivity,?_⟩
  intro Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ
  dsimp only
  intro hsol hb w z H hH hwz hwzl
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let J := fun p => (![r p,Ω2 p,0,0,w p,z p,Λ] : ScalarJet)
  let D := 1+2*|k|+2*k^2+H
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hK : |k|=k := abs_of_nonneg hk
  have hJ : ∀ p ∈ Q, J p ∈ scalarJetBox r₀ k := by
    intro p hp
    obtain ⟨hΩ,hr,_,_,_,_⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
    exact ctxHol_jet7_mem hk (hb.2.2.1 p hp) hr hΩ
      (by simpa only [abs_zero] using hk) (by simpa only [abs_zero] using hk)
      (hwz p hp).1 (hwz p hp).2 hb.2.1
  have hvalue (p : ℝ × ℝ) : geometryRadiusFirstValue (J p)=Λ/2*Ω2 p*(w p*r p+z p) := rfl
  constructor
  · intro p hp
    have hh := hAb _ (hJ p hp)
    rw [hvalue,Real.norm_eq_abs] at hh
    linarith
  · intro p hp q hq
    have hd : 0 ≤ zDist p q^γ := Real.rpow_nonneg (zDist_nonneg _ _) _
    have hc1 : 2*k ≤ D := by dsimp [D]; rw [hK]; nlinarith [sq_nonneg k]
    have hc2 : 2*k^2 ≤ D := by dsimp [D]; linarith [abs_nonneg k]
    have hcH : H ≤ D := by dsimp [D]; nlinarith [abs_nonneg k,sq_nonneg k]
    have hlo := ctxHol_low_holder_pairs hu hv huLen hvLen hγ0 hγ1 hsol hb p hp q hq
    have hzero : |(0:ℝ)-0| ≤ D*zDist p q^γ := by simp only [sub_self,abs_zero]; positivity
    have hjpair : ‖J p-J q‖ ≤ D*zDist p q^γ := by
      apply ctxHol_jet7_pair (mul_nonneg hD hd)
      · exact hlo.1.trans (mul_le_mul_of_nonneg_right hc1 hd)
      · exact hlo.2.1.trans (mul_le_mul_of_nonneg_right hc2 hd)
      · exact hzero
      · exact hzero
      · exact (hwzl p hp q hq).1.trans (mul_le_mul_of_nonneg_right hcH hd)
      · exact (hwzl p hp q hq).2.trans (mul_le_mul_of_nonneg_right hc1 hd)
      · simpa only [sub_self,abs_zero] using (mul_nonneg hD hd)
    have hh := (hAl _ (hJ p hp) _ (hJ q hq)).trans (mul_le_mul_of_nonneg_left hjpair hA)
    rw [hvalue,hvalue,Real.norm_eq_abs] at hh
    calc _ ≤ A*(D*zDist p q^γ) := hh
         _ ≤ (1+A)*D*zDist p q^γ := by nlinarith [mul_nonneg hD hd]

end CriticalCollapse.CtxHol
