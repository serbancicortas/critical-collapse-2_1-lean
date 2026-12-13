module

public import CriticalCollapse.Proofs.CtxHol2.OmegaLevelTwo

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass

/-- Graph node CTX-HOL: the mixed
second derivative of the radius forcing is expressed using only second log
lapse and second radius derivatives, including all boundary points. -/
theorem ctxHol_radiusForcing_partialV_partialU {Λ : ℝ} {Q : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ Q Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ Q) :
    partialV Q (partialU Q (radiusForcing Λ Ω2 r)) p =
      Λ/2*Ω2 p*(partialV Q (fun p => Real.log (Ω2 p)) p*
        (partialU Q (fun p => Real.log (Ω2 p)) p*r p+partialU Q r p)+
        partialV Q (partialU Q (fun p => Real.log (Ω2 p))) p*r p+
        partialU Q (fun p => Real.log (Ω2 p)) p*partialV Q r p+partialV Q (partialU Q r) p) := by
  let ω := fun p => Real.log (Ω2 p)
  have hQ := hsol.2.1
  have hω : ContDiffOn ℝ 2 ω Q := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have dω := DoubleNull.differentiableWithinAt_partialU hω hQ hp
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  have dr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have dru := DoubleNull.differentiableWithinAt_partialU dr2 hQ hp
  have dΩ := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hdA : DifferentiableWithinAt ℝ (fun p => Λ/2*Ω2 p) Q p := dΩ.const_mul (Λ/2)
  have hdB : DifferentiableWithinAt ℝ (fun p => partialU Q ω p*r p+partialU Q r p) Q p := (dω.mul dr).add dru
  rw [DoubleNull.partialV_congr (fun q hq => ctxHol_radiusForcing_partialU hsol hq) hp]
  have hs := DoubleNull.partialV_add (hQ p hp) (dω.mul dr) dru
  change partialV Q (fun p => partialU Q ω p*r p+partialU Q r p) p = _ at hs
  have hm := DoubleNull.partialV_mul (hQ p hp) dω dr
  change partialV Q (partialU Q ω*r) p = _ at hm
  rw [DoubleNull.partialV_mul (hQ p hp) hdA hdB,
    GT03.partialV_const_mul (Λ/2) (hQ p hp) dΩ,hs,hm,(ctxHol_lapse_derivatives hsol hp).2]
  ring

/-- Graph node CTX-HOL: all second
radius-forcing partials have a uniform sup affine in the actual S_2. This
controls the mixed third radius words without any Holder input. -/
theorem ctxHol_radiusForcing_second_bounds (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ p ∈ Q,
      |partialU Q (partialU Q (radiusForcing Λ Ω2 r)) p| ≤ C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) ∧
      |partialV Q (partialU Q (radiusForcing Λ Ω2 r)) p| ≤ C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) ∧
      |partialU Q (partialV Q (radiusForcing Λ Ω2 r)) p| ≤ C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) ∧
      |partialV Q (partialV Q (radiusForcing Λ Ω2 r)) p| ≤ C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal) := by
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀
  let K := |k|
  let C := 1+K^2*(N*K+K^3+2*K^2+K)
  have hC : 0 < C := by dsimp [C,K]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hK : K=k := abs_of_nonneg hk
  have ht := (hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb).2.1
  have hpure : ∀ p ∈ Q, |partialU Q (partialU Q ω) p| ≤ N*(1+S) ∧ |partialV Q (partialV Q ω) p| ≤ N*(1+S) := by
    intro p hp
    constructor
    · simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using ht ![true,true] p hp
    · simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using ht ![false,false] p hp
  have hpp := ctxHol_radiusForcing_second_bound hu hv hsol hb (by positivity : 0 ≤ N*(1+S)) hpure
  have hc : k^2*(N*(1+S)*k+k^3+2*k^2+k) ≤ C*(1+S) := by
    have hh : 0 ≤ k^2*(k^3+2*k^2+k)*S := by positivity
    dsimp [C]
    rw [hK]
    nlinarith only [hh,hS]
  intro p hp
  obtain ⟨hΩ,hr,_,hω,hr1,hr2⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
  have hO : |partialV Q (partialU Q ω) p| ≤ N*(1+S) := by simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using ht ![false,true] p hp
  have hΛ : |Λ/2| ≤ k := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hb.2.1]
  have hsum : |partialV Q ω p*(partialU Q ω p*r p+partialU Q r p)+partialV Q (partialU Q ω) p*r p+
      partialU Q ω p*partialV Q r p+partialV Q (partialU Q r) p| ≤
      |partialV Q ω p| *(|partialU Q ω p| * |r p|+|partialU Q r p|)+
      |partialV Q (partialU Q ω) p| * |r p|+|partialU Q ω p| * |partialV Q r p|+|partialV Q (partialU Q r) p| := by
    calc _ ≤ |partialV Q ω p*(partialU Q ω p*r p+partialU Q r p)+partialV Q (partialU Q ω) p*r p+
        partialU Q ω p*partialV Q r p|+|partialV Q (partialU Q r) p| := abs_add_le _ _
         _ ≤ (|partialV Q ω p*(partialU Q ω p*r p+partialU Q r p)+partialV Q (partialU Q ω) p*r p|+
           |partialU Q ω p*partialV Q r p|)+|partialV Q (partialU Q r) p| := add_le_add (abs_add_le _ _) le_rfl
         _ ≤ ((|partialV Q ω p*(partialU Q ω p*r p+partialU Q r p)|+|partialV Q (partialU Q ω) p*r p|)+
           |partialU Q ω p*partialV Q r p|)+|partialV Q (partialU Q r) p| := by gcongr; exact abs_add_le _ _
         _ ≤ _ := by simp only [abs_mul]; gcongr; simpa only [abs_mul] using abs_add_le (partialU Q ω p*r p) (partialU Q r p)
  have hVU : |partialV Q (partialU Q (radiusForcing Λ Ω2 r)) p| ≤ C*(1+S) := by
    rw [ctxHol_radiusForcing_partialV_partialU hsol hp]
    change |Λ/2*Ω2 p*(partialV Q ω p*(partialU Q ω p*r p+partialU Q r p)+partialV Q (partialU Q ω) p*r p+
      partialU Q ω p*partialV Q r p+partialV Q (partialU Q r) p)| ≤ _
    calc _ = |Λ/2| * |Ω2 p| * |partialV Q ω p*(partialU Q ω p*r p+partialU Q r p)+partialV Q (partialU Q ω) p*r p+
          partialU Q ω p*partialV Q r p+partialV Q (partialU Q r) p| := by rw [abs_mul,abs_mul]
         _ ≤ k*k*(|partialV Q ω p| *(|partialU Q ω p| * |r p|+|partialU Q r p|)+
           |partialV Q (partialU Q ω) p| * |r p|+|partialU Q ω p| * |partialV Q r p|+|partialV Q (partialU Q r) p|) := by gcongr
         _ ≤ k*k*(k*(k*k+k)+N*(1+S)*k+k*k+k) := by gcongr <;> first | exact hω.1 | exact hω.2 | exact hr1.1 | exact hr1.2 | exact hr2.2.2.1
         _ = k^2*(N*(1+S)*k+k^3+2*k^2+k) := by ring
         _ ≤ _ := hc
  have hUV : |partialU Q (partialV Q (radiusForcing Λ Ω2 r)) p| ≤ C*(1+S) := by
    rw [← Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv) (ctxHol_forcing_regular hsol (fun p hp => hr₀.trans_le (hb.2.2.1 p hp))).2.2.2 hp]
    exact hVU
  exact ⟨((hpp p hp).1).trans hc,hVU,hUV,((hpp p hp).2).trans hc⟩

/-- Graph node CTX-HOL: the two first
radius-forcing derivatives have complete Holder pair bounds affine in S_2.
By the mixed equations these control all mixed third radius words. -/
theorem ctxHol_radius_mixed_third_inputs (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ p ∈ Q, ∀ q ∈ Q,
      |partialU Q (radiusForcing Λ Ω2 r) p-partialU Q (radiusForcing Λ Ω2 r) q| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)*zDist p q^γ ∧
      |partialV Q (radiusForcing Λ Ω2 r) p-partialV Q (radiusForcing Λ Ω2 r) q| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)*zDist p q^γ := by
  obtain ⟨C,hC,hBound⟩ := ctxHol_radiusForcing_second_bounds r₀ k hr₀
  refine ⟨2*C,by positivity,?_⟩
  intro Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ
  dsimp only
  intro hsol hb
  have hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hreg := (ctxHol_forcing_regular hsol hr).2.2.2
  have hh := hBound Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
  have hU := ctxHol_pair_of_partials huLen hvLen hγ0 hγ1 (by positivity : 0 ≤ C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal))
    ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hreg).differentiableOn one_ne_zero)
    (fun p hp => (hh p hp).1) (fun p hp => (hh p hp).2.1)
  have hV := ctxHol_pair_of_partials huLen hvLen hγ0 hγ1 (by positivity : 0 ≤ C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal))
    ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hreg).differentiableOn one_ne_zero)
    (fun p hp => (hh p hp).2.2.1) (fun p hp => (hh p hp).2.2.2)
  intro p hp q hq
  constructor
  · simpa only [mul_assoc] using hU p hp q hq
  · simpa only [mul_assoc] using hV p hp q hq

end CriticalCollapse.CtxHol
