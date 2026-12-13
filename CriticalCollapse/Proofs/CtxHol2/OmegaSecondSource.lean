module

public import CriticalCollapse.Proofs.CtxHol2.LevelTwoSup
public import CriticalCollapse.Proofs.CtxHol2.Geometry

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set Metric

/-- The eight low-order slots r,Omega²,phi_u,phi_v,omega_u,r_u,r_v,Lambda
used by the commuted log lapse remainder. Source:. -/
abbrev OmegaSecondJet := Fin 8 → ℝ

/-- The positive-radius parameter domain of the commuted log lapse source.
Source:. -/
def positiveOmegaSecondJets : Set OmegaSecondJet := {x | 0 < x 0}

/-- The compact low-order parameter box for the commuted lapse source.
Source:. -/
def omegaSecondJetBox (r₀ k : ℝ) : Set OmegaSecondJet := closedBall 0 k ∩ {x | r₀ ≤ x 0}

/-- The remainder in partial_u F_omega after separating -phi_v phi_uu.
Source:. The scalar forcing uses the exact factor 1/(2r). -/
noncomputable def omegaSecondSourceValue (x : OmegaSecondJet) : ℝ :=
  -(x 2 * (-(x 5*x 3+x 6*x 2)/(2*x 0)))+x 7/2*x 1*x 4

/-- The actual source -phi_u F_phi+(Lambda/2)Omega² omega_u in the
commuted log lapse equation, with within-domain derivatives. -/
noncomputable def omegaSecondSourceU (Λ : ℝ) (Q : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialU Q φ p*phiForcing Q r φ p)+Λ/2*Ω2 p*partialU Q (fun p => Real.log (Ω2 p)) p

/-- Graph node CTX-HOL: the commuted lapse
remainder is C1 on its positive-radius low-order parameter domain. -/
theorem ctxHol_omegaSecondSourceValue_smooth :
    ContDiffOn ℝ 1 omegaSecondSourceValue positiveOmegaSecondJets := by
  unfold omegaSecondSourceValue
  apply ContDiffOn.add
  · apply ContDiffOn.neg
    apply ContDiffOn.mul (by fun_prop)
    apply ContDiffOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact mul_ne_zero (by norm_num) (ne_of_gt hx)
  · fun_prop

/-- Graph node CTX-HOL: one constant bounds
the remainder and its parameter Lipschitz norm on the compact source jet box. -/
theorem ctxHol_omegaSecondSource_uniform (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ M : ℝ, 0 ≤ M ∧
    (∀ x ∈ omegaSecondJetBox r₀ k, ‖omegaSecondSourceValue x‖ ≤ M) ∧
    (∀ x ∈ omegaSecondJetBox r₀ k, ∀ y ∈ omegaSecondJetBox r₀ k,
      ‖omegaSecondSourceValue x-omegaSecondSourceValue y‖ ≤ M* ‖x-y‖) := by
  have hcpt : IsCompact (omegaSecondJetBox r₀ k) :=
    (isCompact_closedBall 0 k).inter_right (isClosed_le continuous_const (by fun_prop))
  have hconv : Convex ℝ (omegaSecondJetBox r₀ k) := by
    apply (convex_closedBall (0:OmegaSecondJet) k).inter
    intro x hx y hy a b ha hb hab
    change r₀ ≤ a*x 0+b*y 0
    nlinarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
  exact ctxHol_compact_C1_bound (isOpen_lt continuous_const (by fun_prop)) hcpt hconv
    (fun x hx => hr₀.trans_le hx.2) ctxHol_omegaSecondSourceValue_smooth

/-- Graph node CTX-HOL: the
actual commuted lapse remainder has a top-order-free sup and transverse
Lipschitz bound affine in the actual S_2. Both constants precede every field. -/
theorem ctxHol_omegaSecondSourceU_bounds (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 < D ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      (∀ p ∈ Q, |omegaSecondSourceU Λ Q Ω2 r φ p| ≤ M) ∧
      (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
        |omegaSecondSourceU Λ Q Ω2 r φ (u,v)-omegaSecondSourceU Λ Q Ω2 r φ (u',v)| ≤
          M*D*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)* |u-u'|) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_omegaSecondSource_uniform r₀ k hr₀
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀
  let D := 1+|k|+k^2+N
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨M,D,hM,hD,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  let J := fun p => (![r p,Ω2 p,partialU Q φ p,partialV Q φ p,partialU Q ω p,partialU Q r p,partialV Q r p,Λ] : OmegaSecondJet)
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hlo := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
  have hJ : ∀ p ∈ Q, J p ∈ omegaSecondJetBox r₀ k := by
    intro p hp
    obtain ⟨hΩ,hr,hφ,hω,hr1,_⟩ := hlo p hp
    refine ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hk).mpr ?_),hb.2.2.1 p hp⟩
    intro i
    fin_cases i
    · exact hr
    · exact hΩ
    · exact hφ.1
    · exact hφ.2
    · exact hω.1
    · exact hr1.1
    · exact hr1.2
    · exact hb.2.1
  have hvalue (p : ℝ × ℝ) : omegaSecondSourceValue (J p)=omegaSecondSourceU Λ Q Ω2 r φ p := rfl
  have htop := hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hω2 : ContDiffOn ℝ 2 ω Q := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  let JD := fun p => (![partialU Q r p,partialU Q Ω2 p,partialU Q (partialU Q φ) p,
    partialU Q (partialV Q φ) p,partialU Q (partialU Q ω) p,
    partialU Q (partialU Q r) p,partialU Q (partialV Q r) p,0] : OmegaSecondJet)
  have hJD : ∀ p ∈ Q, HasDerivWithinAt (fun u => J (u,p.2)) (JD p) (Icc u₀ u₁) p.1 := by
    intro p hp
    have hd0 := Calc.hasDerivWithinAt_slice_partialU hp.2 (hr2.differentiableOn (by norm_num) p hp)
    have hd1 := Calc.hasDerivWithinAt_slice_partialU hp.2 (hsol.2.2.1.differentiableOn (by norm_num) p hp)
    have hd2 := Calc.hasDerivWithinAt_slice_partialU hp.2 ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
    have hd3 := Calc.hasDerivWithinAt_slice_partialU hp.2 ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
    have hd4 := Calc.hasDerivWithinAt_slice_partialU hp.2 ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hω2).differentiableOn one_ne_zero p hp)
    have hd5 := Calc.hasDerivWithinAt_slice_partialU hp.2 ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hr2).differentiableOn one_ne_zero p hp)
    have hd6 := Calc.hasDerivWithinAt_slice_partialU hp.2 ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hr2).differentiableOn one_ne_zero p hp)
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · simpa [Q,J,JD] using hd0
    · simpa [Q,J,JD] using hd1
    · simpa [Q,J,JD] using hd2
    · simpa [Q,J,JD] using hd3
    · simpa [Q,J,JD] using hd4
    · simpa [Q,J,JD] using hd5
    · simpa [Q,J,JD] using hd6
    · simpa [Q,J,JD] using hasDerivWithinAt_const p.1 (Icc u₀ u₁) Λ
  have hbd : ∀ p ∈ Q, ‖JD p‖ ≤ D*(1+S) := by
    intro p hp
    obtain ⟨hΩ,_,_,hω,hr1,hr2⟩ := hlo p hp
    have hkD : k ≤ D*(1+S) := by
      have hh : k ≤ D := by dsimp [D]; nlinarith [le_abs_self k,sq_nonneg k]
      exact hh.trans (by nlinarith [mul_nonneg hD.le hS])
    have hk2D : k^2 ≤ D*(1+S) := by
      have hh : k^2 ≤ D := by dsimp [D]; nlinarith [abs_nonneg k]
      exact hh.trans (by nlinarith [mul_nonneg hD.le hS])
    have hND : N*(1+S) ≤ D*(1+S) := mul_le_mul_of_nonneg_right (by dsimp [D]; nlinarith [abs_nonneg k,sq_nonneg k]) (by positivity)
    have hUU : |partialU Q (partialU Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using htop.1 ![true,true] p hp
    have hUV : |partialU Q (partialV Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using htop.1 ![true,false] p hp
    have hOUU : |partialU Q (partialU Q ω) p| ≤ N*(1+S) := by simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using htop.2.1 ![true,true] p hp
    have hΩU : |partialU Q Ω2 p| ≤ k^2 := by
      rw [(ctxHol_lapse_derivatives hsol hp).1,abs_mul]
      nlinarith only [mul_le_mul hΩ hω.1 (abs_nonneg _) hk]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ D*(1+S))).mpr
    intro i
    fin_cases i
    · exact hr1.1.trans hkD
    · exact hΩU.trans hk2D
    · exact hUU.trans hND
    · exact hUV.trans hND
    · exact hOUU.trans hND
    · exact hr2.1.trans hkD
    · exact hr2.2.1.trans hkD
    · change ‖(0:ℝ)‖ ≤ D*(1+S)
      simp only [norm_zero]; positivity
  constructor
  · intro p hp
    have hh := hMb _ (hJ p hp)
    rw [hvalue,Real.norm_eq_abs] at hh
    exact hh
  · intro u hu' u' hu'' v hv'
    have hm := (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => J (u,v)) (f' := fun u => JD (u,v)) (C := D*(1+S))
      (fun u hu => hJD (u,v) ⟨hu,hv'⟩) (fun u hu => hbd (u,v) ⟨hu,hv'⟩) hu'' hu'
    have hh := (hMl _ (hJ (u,v) ⟨hu',hv'⟩) _ (hJ (u',v) ⟨hu'',hv'⟩)).trans
      (mul_le_mul_of_nonneg_left hm hM)
    rw [hvalue,hvalue,Real.norm_eq_abs] at hh
    simpa only [Real.norm_eq_abs,mul_assoc] using hh

/-- The symmetric commuted log lapse remainder -phi_v F_phi+
(Lambda/2)Omega² omega_v, with within-domain derivatives. Source:. -/
noncomputable def omegaSecondSourceV (Λ : ℝ) (Q : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(partialV Q φ p*phiForcing Q r φ p)+Λ/2*Ω2 p*partialV Q (fun p => Real.log (Ω2 p)) p

/-- Graph node CTX-HOL: the
actual commuted lapse remainder has a top-order-free sup and transverse
Lipschitz bound affine in the actual S_2. Both constants precede every field. -/
theorem ctxHol_omegaSecondSourceV_bounds (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 < D ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      (∀ p ∈ Q, |omegaSecondSourceV Λ Q Ω2 r φ p| ≤ M) ∧
      (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
        |omegaSecondSourceV Λ Q Ω2 r φ (u,v)-omegaSecondSourceV Λ Q Ω2 r φ (u,v')| ≤
          M*D*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)* |v-v'|) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_omegaSecondSource_uniform r₀ k hr₀
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀
  let D := 1+|k|+k^2+N
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨M,D,hM,hD,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  let J := fun p => (![r p,Ω2 p,partialV Q φ p,partialU Q φ p,partialV Q ω p,partialV Q r p,partialU Q r p,Λ] : OmegaSecondJet)
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hlo := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
  have hJ : ∀ p ∈ Q, J p ∈ omegaSecondJetBox r₀ k := by
    intro p hp
    obtain ⟨hΩ,hr,hφ,hω,hr1,_⟩ := hlo p hp
    refine ⟨mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hk).mpr ?_),hb.2.2.1 p hp⟩
    intro i
    fin_cases i
    · exact hr
    · exact hΩ
    · exact hφ.2
    · exact hφ.1
    · exact hω.2
    · exact hr1.2
    · exact hr1.1
    · exact hb.2.1
  have hvalue (p : ℝ × ℝ) : omegaSecondSourceValue (J p)=omegaSecondSourceV Λ Q Ω2 r φ p := by
    dsimp [J,omegaSecondSourceValue,omegaSecondSourceV,phiForcing]
    ring
  have htop := hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hω2 : ContDiffOn ℝ 2 ω Q := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  let JD := fun p => (![partialV Q r p,partialV Q Ω2 p,partialV Q (partialV Q φ) p,
    partialV Q (partialU Q φ) p,partialV Q (partialV Q ω) p,
    partialV Q (partialV Q r) p,partialV Q (partialU Q r) p,0] : OmegaSecondJet)
  have hJD : ∀ p ∈ Q, HasDerivWithinAt (fun v => J (p.1,v)) (JD p) (Icc v₀ v₁) p.2 := by
    intro p hp
    have hd0 := Calc.hasDerivWithinAt_slice_partialV hp.1 (hr2.differentiableOn (by norm_num) p hp)
    have hd1 := Calc.hasDerivWithinAt_slice_partialV hp.1 (hsol.2.2.1.differentiableOn (by norm_num) p hp)
    have hd2 := Calc.hasDerivWithinAt_slice_partialV hp.1 ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
    have hd3 := Calc.hasDerivWithinAt_slice_partialV hp.1 ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
    have hd4 := Calc.hasDerivWithinAt_slice_partialV hp.1 ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hω2).differentiableOn one_ne_zero p hp)
    have hd5 := Calc.hasDerivWithinAt_slice_partialV hp.1 ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hr2).differentiableOn one_ne_zero p hp)
    have hd6 := Calc.hasDerivWithinAt_slice_partialV hp.1 ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hr2).differentiableOn one_ne_zero p hp)
    apply hasDerivWithinAt_pi.mpr
    intro i
    fin_cases i
    · simpa [Q,J,JD] using hd0
    · simpa [Q,J,JD] using hd1
    · simpa [Q,J,JD] using hd2
    · simpa [Q,J,JD] using hd3
    · simpa [Q,J,JD] using hd4
    · simpa [Q,J,JD] using hd5
    · simpa [Q,J,JD] using hd6
    · simpa [Q,J,JD] using hasDerivWithinAt_const p.2 (Icc v₀ v₁) Λ
  have hbd : ∀ p ∈ Q, ‖JD p‖ ≤ D*(1+S) := by
    intro p hp
    obtain ⟨hΩ,_,_,hω,hr1,hr2⟩ := hlo p hp
    have hkD : k ≤ D*(1+S) := by
      have hh : k ≤ D := by dsimp [D]; nlinarith [le_abs_self k,sq_nonneg k]
      exact hh.trans (by nlinarith [mul_nonneg hD.le hS])
    have hk2D : k^2 ≤ D*(1+S) := by
      have hh : k^2 ≤ D := by dsimp [D]; nlinarith [abs_nonneg k]
      exact hh.trans (by nlinarith [mul_nonneg hD.le hS])
    have hND : N*(1+S) ≤ D*(1+S) := mul_le_mul_of_nonneg_right (by dsimp [D]; nlinarith [abs_nonneg k,sq_nonneg k]) (by positivity)
    have hUU : |partialV Q (partialV Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using htop.1 ![false,false] p hp
    have hUV : |partialV Q (partialU Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using htop.1 ![false,true] p hp
    have hOUU : |partialV Q (partialV Q ω) p| ≤ N*(1+S) := by simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using htop.2.1 ![false,false] p hp
    have hΩU : |partialV Q Ω2 p| ≤ k^2 := by
      rw [(ctxHol_lapse_derivatives hsol hp).2,abs_mul]
      nlinarith only [mul_le_mul hΩ hω.2 (abs_nonneg _) hk]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ D*(1+S))).mpr
    intro i
    fin_cases i
    · exact hr1.2.trans hkD
    · exact hΩU.trans hk2D
    · exact hUU.trans hND
    · exact hUV.trans hND
    · exact hOUU.trans hND
    · exact hr2.2.2.2.trans hkD
    · exact hr2.2.2.1.trans hkD
    · change ‖(0:ℝ)‖ ≤ D*(1+S)
      simp only [norm_zero]; positivity
  constructor
  · intro p hp
    have hh := hMb _ (hJ p hp)
    rw [hvalue,Real.norm_eq_abs] at hh
    exact hh
  · intro v hv' v' hv'' u hu'
    have hm := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => J (u,v)) (f' := fun v => JD (u,v)) (C := D*(1+S))
      (fun v hv => hJD (u,v) ⟨hu',hv⟩) (fun v hv => hbd (u,v) ⟨hu',hv⟩) hv'' hv'
    have hh := (hMl _ (hJ (u,v) ⟨hu',hv'⟩) _ (hJ (u,v') ⟨hu',hv''⟩)).trans
      (mul_le_mul_of_nonneg_left hm hM)
    rw [hvalue,hvalue,Real.norm_eq_abs] at hh
    simpa only [Real.norm_eq_abs,mul_assoc] using hh

end CriticalCollapse.CtxHol
