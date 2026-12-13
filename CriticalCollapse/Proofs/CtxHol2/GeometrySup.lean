module

public import CriticalCollapse.Proofs.CtxHol2.Geometry
public import CriticalCollapse.Proofs.CtxHol2.NullBounds
public import CriticalCollapse.Proofs.CtxHol2.TransportBounds

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral ZClass

/-- Graph node CTX-HOL: the commuted
log lapse forcing is bounded linearly in the pure second scalar derivative,
with a remainder depending only on the source low-order bounds. -/
theorem ctxHol_omegaForcing_derivative_bound {Λ r₀ k u₀ u₁ v₀ v₁ W T : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hb : BaseBounds Λ r₀ k (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hr₀ : 0 < r₀) (_hW : 0 ≤ W) (hT : 0 ≤ T)
    (hF : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |phiForcing (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p| ≤ W)
    (hpure : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) φ) p| ≤ T ∧
      |partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) φ) p| ≤ T) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    ∀ p ∈ Q, |partialU Q (omegaForcing Λ Q Ω2 φ) p| ≤ T*k+k*W+k^3 ∧
      |partialV Q (omegaForcing Λ Q Ω2 φ) p| ≤ T*k+k*W+k^3 := by
  dsimp only
  intro p hp
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  obtain ⟨hΩ,_,hφ,hω,_,_⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
  have hΛ : |Λ/2| ≤ k := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hb.2.1]
  have hbd {x y z w o : ℝ} (hx : |x| ≤ T) (hy : |y| ≤ k) (hz : |z| ≤ k)
      (hw : |w| ≤ k) (ho : |o| ≤ k) :
      |-x*y-z*phiForcing (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p + Λ/2*o*w| ≤ T*k+k*W+k^3 := by
    have hh : |-x*y-z*phiForcing (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p| ≤
        |x| * |y| + |z| * |phiForcing (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p| := by
      simpa only [abs_mul,abs_neg] using abs_sub (-x*y) (z*phiForcing (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p)
    calc |-x*y-z*phiForcing (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p + Λ/2*o*w|
        ≤ |-x*y-z*phiForcing (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p| + |Λ/2*o*w| := abs_add_le _ _
      _ ≤ (|x| * |y| + |z| * |phiForcing (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ p|) + |Λ/2*o*w| :=
        add_le_add hh le_rfl
      _ ≤ T*k+k*W+k*k*k := by rw [abs_mul,abs_mul]; gcongr; exact hF p hp
      _ = T*k+k*W+k^3 := by ring
  constructor
  · rw [ctxHol_omegaForcing_partialU hsol hr hp]
    exact hbd (hpure p hp).1 hφ.2 hφ.1 hω.1 hΩ
  · rw [ctxHol_omegaForcing_partialV hsol hr (ctxHol_rectangle_closure_interior hu hv) hp]
    exact hbd (hpure p hp).2 hφ.1 hφ.2 hω.2 hΩ

/-- Graph node CTX-HOL: both pure second
log lapse derivatives satisfy a uniform affine edge-sup bound. The constant is
chosen only from r0,k before Lambda, the rectangle, and the solution. -/
theorem ctxHol_omega_second_pure_sup (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ p ∈ Q,
      |partialU Q (partialU Q (fun p => Real.log (Ω2 p))) p| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) ∧
      |partialV Q (partialV Q (fun p => Real.log (Ω2 p))) p| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) := by
  obtain ⟨Cφ,hCφ,hφ⟩ := ctxHol_scalar_second_pure_sup r₀ k hr₀
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let K := |k|
  let C := 1+Cφ*K+K*W+K^3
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
  have hbu := ctxHol_volterra_sup_u (S := S) (B := Cφ*(1+S)*k+k*W+k^3)
    (by positivity) hvLen (fun p hp => (hforce p hp).1)
    (fun u hu => (hedge.1 u hu).2.1) htr.1
  have hbv := ctxHol_volterra_sup_v (S := S) (B := Cφ*(1+S)*k+k*W+k^3)
    (by positivity) huLen (fun p hp => (hforce p hp).2)
    (fun v hv => (hedge.2 v hv).2.1) htr.2
  have hc : S+(Cφ*(1+S)*k+k*W+k^3) ≤ C*(1+S) := by
    dsimp [C]
    rw [hK]
    nlinarith [mul_nonneg hS (mul_nonneg hk hW),mul_nonneg hS (pow_nonneg hk 3)]
  intro p hp
  exact ⟨(hbu p hp).trans hc,(hbv p hp).trans hc⟩

/-- Graph node CTX-HOL: the twice-commuted
radius forcing is linear in the pure second log lapse derivative, with all other
factors controlled by the source low-order size. -/
theorem ctxHol_radiusForcing_second_bound {Λ r₀ k u₀ u₁ v₀ v₁ T : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hb : BaseBounds Λ r₀ k (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hT : 0 ≤ T)
    (hpure : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      |partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (fun p => Real.log (Ω2 p))) p| ≤ T ∧
      |partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (fun p => Real.log (Ω2 p))) p| ≤ T) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    ∀ p ∈ Q, |partialU Q (partialU Q (radiusForcing Λ Ω2 r)) p| ≤
        k^2*(T*k+k^3+2*k^2+k) ∧
      |partialV Q (partialV Q (radiusForcing Λ Ω2 r)) p| ≤
        k^2*(T*k+k^3+2*k^2+k) := by
  dsimp only
  intro p hp
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  obtain ⟨hΩ,hr,_,hω,hr1,hr2⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
  have hΛ : |Λ/2| ≤ k := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hb.2.1]
  have hbd {x w y z : ℝ} (hx : |x| ≤ T) (hw : |w| ≤ k) (hy : |y| ≤ k) (hz : |z| ≤ k) :
      |Λ/2*Ω2 p*(x*r p+w^2*r p+2*w*y+z)| ≤ k^2*(T*k+k^3+2*k^2+k) := by
    have hi : |x*r p+w^2*r p+2*w*y+z| ≤ |x| * |r p| + |w|^2* |r p| +2* |w| * |y| + |z| := by
      calc _ ≤ |x*r p+w^2*r p+2*w*y| + |z| := abs_add_le _ _
           _ ≤ |x*r p+w^2*r p| + |2*w*y| + |z| := add_le_add (abs_add_le _ _) le_rfl
           _ ≤ (|x*r p| + |w^2*r p|)+ |2*w*y| + |z| := by gcongr; exact abs_add_le _ _
           _ = _ := by simp only [abs_mul,abs_pow]; norm_num
    calc _ = |Λ/2| * |Ω2 p| * |x*r p+w^2*r p+2*w*y+z| := by rw [abs_mul,abs_mul]
         _ ≤ k*k*(|x| * |r p| + |w|^2 * |r p| + 2* |w| * |y| + |z|) := by gcongr
         _ ≤ k*k*(T*k+k^2*k+2*k*k+k) := by gcongr
         _ = _ := by ring
  constructor
  · rw [ctxHol_radiusForcing_partialU_partialU hsol hp]
    exact hbd (hpure p hp).1 hω.1 hr1.1 hr2.1
  · rw [ctxHol_radiusForcing_partialV_partialV hsol hp]
    exact hbd (hpure p hp).2 hω.2 hr1.2 hr2.2.2.2

/-- Graph node CTX-HOL: both pure third
radius derivatives satisfy an affine bound in the actual six source edge sups,
after propagating scalar and log lapse sups. Constants precede every solution. -/
theorem ctxHol_radius_third_pure_sup (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ p ∈ Q,
      |partialU Q (partialU Q (partialU Q r)) p| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) ∧
      |partialV Q (partialV Q (partialV Q r)) p| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) := by
  obtain ⟨Cω,hCω,hω⟩ := ctxHol_omega_second_pure_sup r₀ k hr₀
  let K := |k|
  let C := 1+K^2*(Cω*K+K^3+2*K^2+K)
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
  have hbu := ctxHol_volterra_sup_u (S := S) (B := k^2*(Cω*(1+S)*k+k^3+2*k^2+k))
    (by positivity) hvLen (fun p hp => (hforce p hp).1)
    (fun u hu => (hedge.1 u hu).2.2) htr.1
  have hbv := ctxHol_volterra_sup_v (S := S) (B := k^2*(Cω*(1+S)*k+k^3+2*k^2+k))
    (by positivity) huLen (fun p hp => (hforce p hp).2)
    (fun v hv => (hedge.2 v hv).2.2) htr.2
  have hc : S+k^2*(Cω*(1+S)*k+k^3+2*k^2+k) ≤ C*(1+S) := by
    dsimp [C]
    rw [hK]
    have hh : 0 ≤ k^2*(k^3+2*k^2+k)*S := by positivity
    nlinarith only [hh]
  intro p hp
  exact ⟨(hbu p hp).trans hc,(hbv p hp).trans hc⟩

/-- Graph node CTX-HOL: the mixed third
radius derivatives are bounded directly by low-order source quantities. -/
theorem ctxHol_radiusForcing_first_bound {Λ r₀ k u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hb : BaseBounds Λ r₀ k (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    ∀ p ∈ Q, |partialU Q (radiusForcing Λ Ω2 r) p| ≤ k^2*(k^2+k) ∧
      |partialV Q (radiusForcing Λ Ω2 r) p| ≤ k^2*(k^2+k) := by
  dsimp only
  intro p hp
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  obtain ⟨hΩ,hr,_,hω,hr1,_⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
  have hΛ : |Λ/2| ≤ k := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hb.2.1]
  have hbd {w z : ℝ} (hw : |w| ≤ k) (hz : |z| ≤ k) :
      |Λ/2*Ω2 p*(w*r p+z)| ≤ k^2*(k^2+k) := by
    have hi : |w*r p+z| ≤ |w| * |r p| + |z| := by simpa only [abs_mul] using abs_add_le (w*r p) z
    calc _ = |Λ/2| * |Ω2 p| * |w*r p+z| := by rw [abs_mul,abs_mul]
         _ ≤ k*k*(|w| * |r p| + |z|) := by gcongr
         _ ≤ k*k*(k*k+k) := by gcongr
         _ = _ := by ring
  constructor
  · rw [ctxHol_radiusForcing_partialU hsol hp]
    exact hbd hω.1 hr1.1
  · rw [ctxHol_radiusForcing_partialV hsol hp]
    exact hbd hω.2 hr1.2

end CriticalCollapse.CtxHol
