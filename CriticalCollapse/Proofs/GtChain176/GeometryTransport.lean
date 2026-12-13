module

public import CriticalCollapse.Proofs.GtChain176.Geometry

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b

/-- Graph node C3-HOL: the actual pure third log
lapse and fourth radius jets satisfy their transport equations in both
null directions, at exactly the available classical regularity. -/
theorem c3Hol_geometry_top_transport {Λ u₀ u₁ v₀ v₁ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hs : IsDoubleNullSolution 3 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω r φ)
    (hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, 0 < r p) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let ω := fun q => Real.log (Ω q)
    (∀ p ∈ Q, HasDerivWithinAt (fun v => pd Q true (pd Q true (pd Q true ω)) (p.1,v))
      (-(pd Q false φ p)*pd Q true (pd Q true (pd Q true φ)) p+omegaRemainder3 Λ Q true Ω r φ p)
      (Icc v₀ v₁) p.2) ∧
    (∀ p ∈ Q, HasDerivWithinAt (fun u => pd Q false (pd Q false (pd Q false ω)) (u,p.2))
      (-(pd Q true φ p)*pd Q false (pd Q false (pd Q false φ)) p+omegaRemainder3 Λ Q false Ω r φ p)
      (Icc u₀ u₁) p.1) ∧
    (∀ p ∈ Q, HasDerivWithinAt (fun v => pd Q true (pd Q true (pd Q true (pd Q true r))) (p.1,v))
      (radiusForcing Λ Ω r p*pd Q true (pd Q true (pd Q true ω)) p+radiusRemainder3 Λ Q true Ω r p)
      (Icc v₀ v₁) p.2) ∧
    (∀ p ∈ Q, HasDerivWithinAt (fun u => pd Q false (pd Q false (pd Q false (pd Q false r))) (u,p.2))
      (radiusForcing Λ Ω r p*pd Q false (pd Q false (pd Q false ω)) p+radiusRemainder3 Λ Q false Ω r p)
      (Icc u₀ u₁) p.1) := by
  dsimp only
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have cr : ContDiffOn ℝ 4 r Q := by simpa [Q] using hs.2.2.2.1
  have cp := hs.2.2.2.2.1
  have cΩ := hs.2.2.1
  have hΩ := hs.2.2.2.2.2.1
  have cw : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) Q := cΩ.log (fun p hp => (hΩ p hp).ne')
  have hs2 : IsDoubleNullSolution 2 Λ Q Ω r φ :=
    ⟨by norm_num,hs.2.1,cΩ.of_le (by norm_num),cr.of_le (by norm_num),cp.of_le (by norm_num),hs.2.2.2.2.2⟩
  have heq := ctxHol_mixed_equations hs2 hr
  have creg := c3Hol_geometry_regular (Λ := Λ) hs.2.1 cΩ cr cp hΩ hr
  have htω := ctxHol_wave_top_transverse hu hv 2 hs.2.1 (by simpa [Q] using cw)
    (cw.of_le (by norm_num)) creg.1 heq.2.1
  have htr := ctxHol_wave_top_transverse hu hv 3 hs.2.1 (by simpa [Q] using cr)
    (cr.of_le (by norm_num)) creg.2.1 heq.2.2
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at htω htr
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    exact (htω.1 p hp).congr_deriv (c3Hol_omega_commute_twice hs.2.1 cΩ cr cp hΩ hr true
      (c3Hol_scalar_mixed hu hv hs hr true) hp)
  · intro p hp
    exact (htω.2 p hp).congr_deriv (c3Hol_omega_commute_twice hs.2.1 cΩ cr cp hΩ hr false
      (c3Hol_scalar_mixed hu hv hs hr false) hp)
  · intro p hp
    exact (htr.1 p hp).congr_deriv (c3Hol_radius_commute_thrice hs.2.1 cΩ cr cp hΩ hr true hp)
  · intro p hp
    exact (htr.2 p hp).congr_deriv (c3Hol_radius_commute_thrice hs.2.1 cΩ cr cp hΩ hr false hp)

end CriticalCollapse.GtChain176
