module

public import CriticalCollapse.Proofs.CtxHol2.GeometrySup
public import CriticalCollapse.Proofs.CtxHol2.ScalarLength

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral ZClass

/-- Graph node CTX-HOL: both pure second
log lapse derivatives satisfy a uniform affine edge-sup bound. The constant is
chosen only from r0,k,ell before Lambda, the rectangle, and the solution. -/
theorem ctxHol_omega_second_pure_sup_length (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ p ∈ Q,
      |partialU Q (partialU Q (fun p => Real.log (Ω2 p))) p| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) ∧
      |partialV Q (partialV Q (fun p => Real.log (Ω2 p))) p| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) := by
  obtain ⟨Cφ,hCφ,hφ⟩ := ctxHol_scalar_second_pure_sup_length r₀ k hr₀ ell hell
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let K := |k|
  let C := 1+ell*(Cφ*K+K*W+K^3)
  have hC : 0 < C := by dsimp [C,K]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hK : K=k := abs_of_nonneg hk
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hedge := ctxHol_edgeTwoSup_real_bounds hu hv hsol
  have hpure := hφ Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb S hS
    (fun u hu => (hedge.1 u hu).1) (fun v hv => (hedge.2 v hv).1)
  have hF : ∀ p ∈ Q, |phiForcing Q r φ p| ≤ W := by
    intro p hp
    have hj := (ctxHol_scalarJets_mem_of_base hu hv hsol hb hp).1
    have hh := hWb _ hj
    change ‖phiForcing Q r φ p‖ ≤ W at hh
    simpa only [Real.norm_eq_abs] using hh
  have hforce := ctxHol_omegaForcing_derivative_bound hu hv hsol hb hr₀ hW
    (by positivity : 0 ≤ Cφ*(1+S)) hF hpure
  have htr := ctxHol_omega_transports hu.ne hv.ne
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hsol)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hr) 1 le_rfl
  simp only [uIcc_of_le hu.le,uIcc_of_le hv.le,Function.iterate_succ_apply,
    Function.iterate_zero_apply] at htr
  have hbu := ctxHol_volterra_sup_u_length (S := S) (B := Cφ*(1+S)*k+k*W+k^3)
    (by positivity) hvLen (fun p hp => (hforce p hp).1)
    (fun u hu => (hedge.1 u hu).2.1) htr.1
  have hbv := ctxHol_volterra_sup_v_length (S := S) (B := Cφ*(1+S)*k+k*W+k^3)
    (by positivity) huLen (fun p hp => (hforce p hp).2)
    (fun v hv => (hedge.2 v hv).2.1) htr.2
  have hc : S+ell*(Cφ*(1+S)*k+k*W+k^3) ≤ C*(1+S) := by
    dsimp [C]
    rw [hK]
    have hh : 0 ≤ ell*(k*W+k^3)*S := by positivity
    nlinarith only [hh]
  intro p hp
  exact ⟨(hbu p hp).trans hc,(hbv p hp).trans hc⟩

/-- Graph node CTX-HOL: both pure third
radius derivatives satisfy an affine bound in the actual six source edge sups,
after propagating scalar and log lapse sups. Constants precede every solution. -/
theorem ctxHol_radius_third_pure_sup_length (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ p ∈ Q,
      |partialU Q (partialU Q (partialU Q r)) p| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) ∧
      |partialV Q (partialV Q (partialV Q r)) p| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) := by
  obtain ⟨Cω,hCω,hω⟩ := ctxHol_omega_second_pure_sup_length r₀ k hr₀ ell hell
  let K := |k|
  let C := 1+ell*K^2*(Cω*K+K^3+2*K^2+K)
  have hC : 0 < C := by dsimp [C,K]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hK : K=k := abs_of_nonneg hk
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hedge := ctxHol_edgeTwoSup_real_bounds hu hv hsol
  have hpure := hω Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
  have hforce := ctxHol_radiusForcing_second_bound hu hv hsol hb
    (by positivity : 0 ≤ Cω*(1+S)) hpure
  have htr := ctxHol_radius_transports hu.ne hv.ne
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hsol)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using hr) 2 le_rfl
  simp only [uIcc_of_le hu.le,uIcc_of_le hv.le,Function.iterate_succ_apply,
    Function.iterate_zero_apply] at htr
  have hbu := ctxHol_volterra_sup_u_length (S := S) (B := k^2*(Cω*(1+S)*k+k^3+2*k^2+k))
    (by positivity) hvLen (fun p hp => (hforce p hp).1)
    (fun u hu => (hedge.1 u hu).2.2) htr.1
  have hbv := ctxHol_volterra_sup_v_length (S := S) (B := k^2*(Cω*(1+S)*k+k^3+2*k^2+k))
    (by positivity) huLen (fun p hp => (hforce p hp).2)
    (fun v hv => (hedge.2 v hv).2.2) htr.2
  have hc : S+ell*(k^2*(Cω*(1+S)*k+k^3+2*k^2+k)) ≤ C*(1+S) := by
    dsimp [C]
    rw [hK]
    have hh : 0 ≤ ell*k^2*(k^3+2*k^2+k)*S := by positivity
    nlinarith only [hh]
  intro p hp
  exact ⟨(hbu p hp).trans hc,(hbv p hp).trans hc⟩

end CriticalCollapse.CtxHol
