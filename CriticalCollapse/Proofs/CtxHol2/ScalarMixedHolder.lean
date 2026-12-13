module

public import CriticalCollapse.Proofs.CtxHol2.JetDerivative
public import CriticalCollapse.Proofs.CtxHol2.LowHolder

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set ZClass

/-- Graph node CTX-HOL: the scalar
wave forcing, hence both mixed second scalar derivatives, has a uniform Holder
pair bound linear in the actual S_2 and independent of E_2. -/
theorem ctxHol_scalar_mixed_second_pairs (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ p ∈ Q, ∀ q ∈ Q,
      |partialU Q (partialV Q φ) p-partialU Q (partialV Q φ) q| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)*zDist p q^γ ∧
      |partialV Q (partialU Q φ) p-partialV Q (partialU Q φ) q| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)*zDist p q^γ := by
  obtain ⟨M,hM,hMb,_⟩ := ctxHol_scalarCoefficients_uniform r₀ k hr₀
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀
  let C := 1+2*(M*N+M)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  let B := (M*N+M)*(1+S)
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have ht := (hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb).1
  have hder : ∀ p ∈ Q, |partialU Q (phiForcing Q r φ) p| ≤ B ∧
      |partialV Q (phiForcing Q r φ) p| ≤ B := by
    intro p hp
    have hj := ctxHol_scalarJets_mem_of_base hu hv hsol hb hp
    have hcu := hMb _ hj.1
    have hcv := hMb _ hj.2
    rw [ctxHol_scalarJetU_coefficients] at hcu
    rw [ctxHol_scalarJetV_coefficients] at hcv
    have hcu' := norm_prod_le_iff.mp hcu
    have hcv' := norm_prod_le_iff.mp hcv
    have hUU : |partialU Q (partialU Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht ![true,true] p hp
    have hVV : |partialV Q (partialV Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht ![false,false] p hp
    have hbound {a x b : ℝ} (ha : |a| ≤ M) (hx : |x| ≤ N*(1+S)) (hb : |b| ≤ M) : |a*x+b| ≤ B := by
      calc _ ≤ |a| * |x|+|b| := by simpa only [abs_mul] using abs_add_le (a*x) b
           _ ≤ M*(N*(1+S))+M := by gcongr
           _ ≤ B := by dsimp [B]; nlinarith [mul_nonneg hM hS]
    constructor
    · rw [ctxHol_phiForcing_partialU hsol hr hp]
      exact hbound (by simpa only [Real.norm_eq_abs] using hcu'.1) hUU (by simpa only [Real.norm_eq_abs] using hcu'.2)
    · rw [ctxHol_phiForcing_partialV hsol hr (ctxHol_rectangle_closure_interior hu hv) hp]
      exact hbound (by simpa only [Real.norm_eq_abs] using hcv'.1) hVV (by simpa only [Real.norm_eq_abs] using hcv'.2)
  have hpair := ctxHol_pair_of_partials huLen hvLen hγ0 hγ1 hB
    ((ctxHol_forcing_regular hsol hr).2.1.differentiableOn one_ne_zero)
    (fun p hp => (hder p hp).1) (fun p hp => (hder p hp).2)
  intro p hp q hq
  have hh : |phiForcing Q r φ p-phiForcing Q r φ q| ≤ C*(1+S)*zDist p q^γ := by
    have hc : 2*B ≤ C*(1+S) := by dsimp [B,C]; nlinarith
    exact (hpair p hp q hq).trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (zDist_nonneg _ _) _))
  have heq := (ctxHol_mixed_equations hsol hr).1
  constructor
  · rw [heq hp,heq hq]; exact hh
  · rw [Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv) hsol.2.2.2.2.1 hp,
      Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv) hsol.2.2.2.2.1 hq,
      heq hp,heq hq]
    exact hh

end CriticalCollapse.CtxHol
