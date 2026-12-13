module

public import CriticalCollapse.Proofs.CtxHol2.OmegaSecondHolder

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt Loc4b ZClass

/-- Graph node CTX-HOL: both mixed
second log lapse derivatives have Holder pair bounds affine in the actual S_2,
using only the source low-order bounds and already proved scalar sup estimate. -/
theorem ctxHol_omega_mixed_second_pairs (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let ω := fun p => Real.log (Ω2 p)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ p ∈ Q, ∀ q ∈ Q,
      |partialU Q (partialV Q ω) p-partialU Q (partialV Q ω) q| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)*zDist p q^γ ∧
      |partialV Q (partialU Q ω) p-partialV Q (partialU Q ω) q| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)*zDist p q^γ := by
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let K := |k|
  let C := 1+2*(N*K+K*W+K^3)
  have hC : 0 < C := by dsimp [C,K]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hK : K=k := abs_of_nonneg hk
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have ht := (hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb).1
  have hpure : ∀ p ∈ Q, |partialU Q (partialU Q φ) p| ≤ N*(1+S) ∧ |partialV Q (partialV Q φ) p| ≤ N*(1+S) := by
    intro p hp
    constructor
    · simpa [Q,List.ofFn_succ,pd] using ht ![true,true] p hp
    · simpa [Q,List.ofFn_succ,pd] using ht ![false,false] p hp
  have hF : ∀ p ∈ Q, |phiForcing Q r φ p| ≤ W := by
    intro p hp
    have hh := hWb _ (ctxHol_scalarJets_mem_of_base hu hv hsol hb hp).1
    change ‖phiForcing Q r φ p‖ ≤ W at hh
    simpa only [Real.norm_eq_abs] using hh
  have hd := ctxHol_omegaForcing_derivative_bound hu hv hsol hb hr₀ hW
    (by positivity : 0 ≤ N*(1+S)) hF hpure
  let B := (N*k+k*W+k^3)*(1+S)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbd : N*(1+S)*k+k*W+k^3 ≤ B := by
    have hh : 0 ≤ (k*W+k^3)*S := by positivity
    dsimp [B]
    nlinarith only [hh]
  have hpair := ctxHol_pair_of_partials huLen hvLen hγ0 hγ1 hB
    ((ctxHol_forcing_regular hsol hr).2.2.1.differentiableOn one_ne_zero)
    (fun p hp => (hd p hp).1.trans hbd) (fun p hp => (hd p hp).2.trans hbd)
  have hωC := (ctxHol_forcing_regular hsol hr).1
  have heq := (ctxHol_mixed_equations hsol hr).2.1
  intro p hp q hq
  have hh : |omegaForcing Λ Q Ω2 φ p-omegaForcing Λ Q Ω2 φ q| ≤ C*(1+S)*zDist p q^γ := by
    have hc : 2*B ≤ C*(1+S) := by dsimp [B,C]; rw [hK]; nlinarith
    exact (hpair p hp q hq).trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (zDist_nonneg _ _) _))
  constructor
  · rw [heq hp,heq hq]; exact hh
  · rw [Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv) hωC hp,
      Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv) hωC hq,
      heq hp,heq hq]
    exact hh

/-- Graph node CTX-HOL: the
complete log lapse contribution to the level-two source Holder size, including
pure and mixed words in (rho,t), is affine in the actual S_2 and E_2, with its
constant fixed before all exponents, rectangles and fields. -/
theorem ctxHol_omega_levelTwo (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      c3xHolderDerivativeSize 2 (α-1/2) (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω2 p))) ≤
        ENNReal.ofReal C*(1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cu,hCu,hU⟩ := ctxHol_omega_second_u_holder r₀ k hr₀
  obtain ⟨Cv,hCv,hV⟩ := ctxHol_omega_second_v_holder r₀ k hr₀
  obtain ⟨Cm,hCm,hM⟩ := ctxHol_omega_mixed_second_pairs r₀ k hr₀
  let B := Cu+Cv+Cm
  have hB : 0 < B := by dsimp [B]; positivity
  have hCuB : Cu ≤ B := by dsimp [B]; linarith
  have hCvB : Cv ≤ B := by dsimp [B]; linarith
  have hCmB : Cm ≤ B := by dsimp [B]; linarith
  refine ⟨8*B,by positivity,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let E := edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ
  have hSfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  by_cases hfin : E=⊤
  · change _ ≤ ENNReal.ofReal (8*B)*(1+S+E)
    have hc : ENNReal.ofReal (8*B) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 8*B)).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    let γ := α-1/2
    let T := 1+S.toReal+E.toReal
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
    have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
    have he (A : ℝ) (hA : 0 ≤ A) : ENNReal.ofReal (A*T)=ENNReal.ofReal A*(1+S+E) := by
      rw [ENNReal.ofReal_mul hA]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    have hu0 := hU Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
    have hv0 := hV Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
    change holderSemi γ Q (partialU Q (partialU Q (fun p => Real.log (Ω2 p)))) ≤ ENNReal.ofReal Cu*(1+S+E) at hu0
    change holderSemi γ Q (partialV Q (partialV Q (fun p => Real.log (Ω2 p)))) ≤ ENNReal.ofReal Cv*(1+S+E) at hv0
    rw [← he Cu hCu.le] at hu0
    rw [← he Cv hCv.le] at hv0
    have hup := ctxHol_pair_of_holder_bound (mul_nonneg hB.le hT)
      (hu0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCuB hT)))
    have hvp := ctxHol_pair_of_holder_bound (mul_nonneg hB.le hT)
      (hv0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCvB hT)))
    have hmix := hM Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    have hsmall : Cm*(1+S.toReal) ≤ B*T := mul_le_mul hCmB (by dsimp [T]; linarith) (by positivity) hB.le
    have hwords : ∀ d : Fin 2 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) (fun p => Real.log (Ω2 p))) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) (fun p => Real.log (Ω2 p))) q| ≤ B*T*zDist p q^γ := by
      intro d p hp q hq
      have huu := hup p hp q hq
      have hvv := hvp p hp q hq
      have huv := ((hmix p hp q hq).1).trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (zDist_nonneg _ _) _))
      have hvu := ((hmix p hp q hq).2).trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg (zDist_nonneg _ _) _))
      cases h0 : d 0 <;> cases h1 : d 1 <;> first
        | simpa [Q,List.ofFn_succ,pd,h0,h1] using huu
        | simpa [Q,List.ofFn_succ,pd,h0,h1] using hvv
        | simpa [Q,List.ofFn_succ,pd,h0,h1] using huv
        | simpa [Q,List.ofFn_succ,pd,h0,h1] using hvu
    have hωC := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
    have hs := ctxHol_holderSize_of_null_pairs hsol.2.1 2 hωC (mul_nonneg hB.le hT) hγ0 hγ1 hwords
    have hs' : c3xHolderDerivativeSize 2 γ (rhoTDomain Q) (pullbackRhoT (fun p => Real.log (Ω2 p))) ≤ ENNReal.ofReal (8*(B*T)) := by
      simpa only [show (2:ℝ)^(2+1)=8 by norm_num] using hs
    rw [← mul_assoc,he (8*B) (by positivity)] at hs'
    exact hs'

end CriticalCollapse.CtxHol
