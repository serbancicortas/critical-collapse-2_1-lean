module

public import CriticalCollapse.Proofs.Prio9.UniformIntervalReference
public import CriticalCollapse.Proofs.Prio9.UniformOriginalConeExistence
public import CriticalCollapse.Proofs.Prio9.ReferenceScalarJetsC3
public import CriticalCollapse.Proofs.Prio9.ReferenceRadiusJets

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt Bnc181 YClass
open scoped ContDiff

/-- Graph node BN-07: a COMMON positive width, chosen from only
Lambda, the original interval cap and original C3/C4 data norm bounds,
works for EVERY source datum and compatible cone. The representative,
reference, approximations, uniform estimates, limit and seam are internal.
The conclusion includes every original-data centre clause with within-source
derivatives and uniqueness in that SAME C2 comparison class.
No predecessor, solution, representative or analytic estimate is assumed. -/
theorem bn07_mixedCorner_uniform {Λ L KA KC : ℝ}
    (hΛ : Λ < 0) (hL : 0 < L) (hKA : 0 ≤ KA) (hKC : 0 ≤ KC)
 :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ L ∧
    ∀ (c : ℝ) (a rC wC φC : ℝ → ℝ)
    (_ha : ContDiffOn ℝ ∞ a (Icc (c-L) c))
    (_cr : ContDiffOn ℝ 4 rC (Icc 0 L)) (_cw : ContDiffOn ℝ 3 wC (Icc 0 L))
    (_cp : ContDiffOn ℝ 3 φC (Icc 0 L))
    (_hw0 : wC 0=0) (_hr0 : rC 0=0) (_hr1 : derivWithin rC (Icc 0 L) 0=1/2)
    (_hr2 : iteratedDerivWithin 2 rC (Icc 0 L) 0=0)
    (_hr3 : iteratedDerivWithin 3 rC (Icc 0 L) 0=|Λ|/4)
    (_hr4 : iteratedDerivWithin 4 rC (Icc 0 L) 0=0)
    (_hp0 : φC 0=a c)
    (_hp1 : derivWithin φC (Icc 0 L) 0=derivWithin a (Icc (c-L) c) c/2)
    (_hp2 : iteratedDerivWithin 2 φC (Icc 0 L) 0=
      (3/8:ℝ)*iteratedDerivWithin 2 a (Icc (c-L) c) c)
    (_hp3 : iteratedDerivWithin 3 φC (Icc 0 L) 0=
      (5/16:ℝ)*iteratedDerivWithin 3 a (Icc (c-L) c) c)
    (_ray : ∀ y ∈ Icc 0 L, derivWithin wC (Icc 0 L) y*derivWithin rC (Icc 0 L) y=
      derivWithin (derivWithin rC (Icc 0 L)) (Icc 0 L) y+
        rC y*(derivWithin φC (Icc 0 L) y*derivWithin φC (Icc 0 L) y))
    (_hnA : Bnc238.fC3Norm (c-L) L a ≤ KA)
    (_hnC : ckNorm 3 L φC+ckNorm 3 L wC+ckNorm 4 L rC ≤ KC),
∃ W R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (bnc04Domain (c-δ) c (c+δ)) W R F ∧
      ((∀ p ∈ bnc04Domain (c-δ) c (c+δ), 0 ≤ R p ∧ (R p=0 ↔ p ∈ centerLine)) ∧
        ∀ p ∈ bnc04Domain (c-δ) c (c+δ), p.1=p.2 →
          partialV (bnc04Domain (c-δ) c (c+δ)) R p=1/2 ∧ F p=a p.1 ∧
          partialU (bnc04Domain (c-δ) c (c+δ)) F p=derivWithin a (Icc (c-L) c) p.1/2 ∧
          partialV (bnc04Domain (c-δ) c (c+δ)) F p=derivWithin a (Icc (c-L) c) p.1/2 ∧
          W p=1 ∧ partialU (bnc04Domain (c-δ) c (c+δ)) W p=0 ∧
          partialV (bnc04Domain (c-δ) c (c+δ)) W p=0) ∧
      (∀ y ∈ Icc 0 δ, W (c,c+y)=Real.exp (wC y) ∧ R (c,c+y)=rC y ∧ F (c,c+y)=φC y) ∧
      ∀ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (bnc04Domain (c-δ) c (c+δ)) W' R' F' →
        ((∀ p ∈ bnc04Domain (c-δ) c (c+δ), 0 ≤ R' p ∧ (R' p=0 ↔ p ∈ centerLine)) ∧
          ∀ p ∈ bnc04Domain (c-δ) c (c+δ), p.1=p.2 →
            partialV (bnc04Domain (c-δ) c (c+δ)) R' p=1/2 ∧ F' p=a p.1 ∧
            partialU (bnc04Domain (c-δ) c (c+δ)) F' p=derivWithin a (Icc (c-L) c) p.1/2 ∧
            partialV (bnc04Domain (c-δ) c (c+δ)) F' p=derivWithin a (Icc (c-L) c) p.1/2 ∧
            W' p=1 ∧ partialU (bnc04Domain (c-δ) c (c+δ)) W' p=0 ∧
            partialV (bnc04Domain (c-δ) c (c+δ)) W' p=0) →
        (∀ y ∈ Icc 0 δ, W' (c,c+y)=Real.exp (wC y) ∧ R' (c,c+y)=rC y ∧ F' (c,c+y)=φC y) →
        EqOn W' W (bnc04Domain (c-δ) c (c+δ)) ∧
        EqOn R' R (bnc04Domain (c-δ) c (c+δ)) ∧
        EqOn F' F (bnc04Domain (c-δ) c (c+δ)) := by
  obtain ⟨η,hη,hηL,K,hK,refs⟩ := bn07_uniformIntervalReference hΛ hL hKA
  obtain ⟨δ,hδ,hδη,make⟩ := bn07_uniformOriginalConeExistence hΛ hη hηL hKC hK
  refine ⟨δ,hδ,hδη.trans hηL,?_⟩
  intro c a rC wC φC ha cr cw cp hw0 hr0 hr1 hr2 hr3 hr4 hp0 hp1 hp2 hp3 ray hnA hnC
  obtain ⟨A,hA,he,jets,rS,wS,φS,hsS,hdS,hrS,n2,n3⟩ :=
    refs c a (ha.of_le (by simp)) hnA
  have hc : c ∈ Icc (c-L) c := ⟨by linarith,le_rfl⟩
  have hcη : c ∈ Icc (c-η) (c+η) := ⟨by linarith,by linarith⟩
  have scal := bn07_referenceScalarJets_c3 (by linarith : c-η < c+η) hA hsS hdS c hcη
  have rad := bn07_referenceRadiusJets (by linarith : c-η < c+η) hsS hdS c hcη
  have jet1 := jets 1 (by norm_num) c hc
  simp only [iteratedDerivWithin_one,iteratedDeriv_one] at jet1
  have jp : ∀ j ≤ 3, iteratedDerivWithin j φC (Icc 0 L) 0=
      (partialV (centreTriangle (c-η) (c+η)))^[j] φS (c,c) := by
    intro j hj
    interval_cases j
    · simpa only [iteratedDerivWithin_zero,Function.iterate_zero_apply] using
        hp0.trans ((he hc).symm.trans scal.1.symm)
    · simp only [iteratedDerivWithin_one,Function.iterate_one]
      rw [hp1,jet1]
      exact scal.2.1.symm
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hp2,jets 2 (by norm_num) c hc]
      exact scal.2.2.1.symm
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hp3,jets 3 (by norm_num) c hc]
      exact scal.2.2.2.symm
  have jr : ∀ j ≤ 4, iteratedDerivWithin j rC (Icc 0 L) 0=
      (partialV (centreTriangle (c-η) (c+η)))^[j] rS (c,c) := by
    intro j hj
    interval_cases j
    · simpa only [iteratedDerivWithin_zero,Function.iterate_zero_apply] using hr0.trans rad.1.symm
    · simpa only [iteratedDerivWithin_one,Function.iterate_one] using hr1.trans rad.2.1.symm
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      exact hr2.trans rad.2.2.1.symm
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hr3,rad.2.2.2.1,abs_of_neg hΛ]
      ring
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      exact hr4.trans rad.2.2.2.2.symm
  obtain ⟨W,R,F,sol,data,cone,uniq⟩ := make c A rS wS φS hsS hdS hrS n2 n3
    rC wC φC cr cw cp hw0 hr1 hnC jp jr ray
  have hm : ∀ p ∈ bnc04Domain (c-δ) c (c+δ), p.1=p.2 → p.1 ∈ Icc (c-L) c := by
    intro p hp _
    exact ⟨by linarith [hp.1,hδη.trans hηL],hp.2.1⟩
  have hbc : c-L < c := by linarith
  have hAd : Differentiable ℝ A := hA.differentiable (by norm_num)
  refine ⟨W,R,F,sol,bn07_centerDataWithin_source hbc hAd he hm data,cone,?_⟩
  intro W' R' F' sol' data' cone'
  exact uniq W' R' F' sol' (bn07_centerDataWithin_toRepresentative hbc hAd he hm data') cone'

end CriticalCollapse.Prio9
