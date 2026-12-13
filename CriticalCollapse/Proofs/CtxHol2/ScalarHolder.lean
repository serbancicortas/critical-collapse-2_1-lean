module

public import CriticalCollapse.Proofs.CtxHol2.ScalarFirstBase

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: the level-one scalar
`u`-derivative has the full two-dimensional Holder bound. All constants precede
alpha, rectangles, solutions, and edge data; no top-order sup or interior Holder
finiteness assumption is used. The displayed affine expression is linear in `E`. -/
theorem ctxHol_scalar_first_u_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ α → α ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ E : ℝ, 0 ≤ E →
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      |partialU Q φ (u,v₀) - partialU Q φ (u',v₀)| ≤ E * |u-u'| ^ α) →
    ZClass.holderSemi α Q (partialU Q φ) ≤
      ENNReal.ofReal ((E + M * D * |k| + M * D) * Real.exp M + (M * |k| + M)) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_scalarJet_uniform scalarFirstCoefficients
    ctxHol_scalarFirstCoefficients_smooth r₀ k hr₀
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let D := 1 + |k| + W
  have hD : 0 ≤ D := by positivity
  refine ⟨M,D,hM,hD,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb E hE hedge
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let J := fun p => firstScalarJetU Q r φ p
  let A := fun p => -(partialV Q r p / (2 * r p))
  let R := fun p => -(partialU Q r p * partialV Q φ p) / (2 * r p)
  have hk : 0 ≤ k := by have h := hb.1; linarith
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hjfull := fun p hp => (ctxHol_scalarJets_mem_of_base hu hv hsol hb (p := p) hp).1
  have hj := fun p hp => ctxHol_firstScalarJetU_mem hk (hjfull p hp)
  have hcf : ∀ p, scalarFirstCoefficients (J p) = (A p,R p) := by
    intro p
    simp [J,A,R,scalarFirstCoefficients,firstScalarJetU,firstScalarMask,scalarJetU]
  have hsup : ∀ p ∈ Q, |A p| ≤ M ∧ |R p| ≤ M := by
    intro p hp
    have h := hMb _ (hj p hp)
    rw [hcf] at h
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hφf : ∀ p ∈ Q, |partialU Q φ p| ≤ |k| := by
    intro p hp
    exact (ctxHol_null_first_le hsol.2.1 (hsol.2.2.2.2.1.differentiableOn (by norm_num))
      hk hb.2.2.2.1 hp).1.trans (le_abs_self k)
  have hderivBound : ∀ p ∈ Q,
      ‖![partialU Q r p,partialU Q (partialU Q r) p,partialU Q (partialV Q r) p,
        0,phiForcing Q r φ p,0,0]‖ ≤ D := by
    intro p hp
    have hrf := ctxHol_null_first_le hsol.2.1
      ((hsol.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiableOn (by norm_num))
      hk hb.2.2.2.2.2.1 hp
    have hrs := ctxHol_null_second_le hsol.2.1 (ctxHol_rectangle_closure_interior hu hv)
      (hsol.2.2.2.1.of_le (by norm_num)) hk hb.2.2.2.2.2.2.1 hp
    have hF : |phiForcing Q r φ p| ≤ W := by
      have hh := hWb _ (hjfull p hp)
      change ‖phiForcing Q r φ p‖ ≤ W at hh
      simpa only [Real.norm_eq_abs] using hh
    apply (pi_norm_le_iff_of_nonneg hD).mpr
    intro i
    fin_cases i
    · change |partialU Q r p| ≤ D
      exact hrf.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialU Q (partialU Q r) p| ≤ D
      exact hrs.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialU Q (partialV Q r) p| ≤ D
      exact hrs.2.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |phiForcing Q r φ p| ≤ D
      exact hF.trans (by dsimp [D]; linarith [abs_nonneg k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
  have hJlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      ‖J (u,v) - J (u',v)‖ ≤ D * |u-u'| := by
    intro u hu' u' hu'' v hv'
    have hm := (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => J (u,v))
      (f' := fun u => ![partialU Q r (u,v),partialU Q (partialU Q r) (u,v),
        partialU Q (partialV Q r) (u,v),0,phiForcing Q r φ (u,v),0,0]) (C := D)
      (fun u hu => ctxHol_firstScalarJetU_derivative hsol hr ⟨hu,hv'⟩)
      (fun u hu => hderivBound (u,v) ⟨hu,hv'⟩) hu'' hu'
    simpa only [Real.norm_eq_abs] using hm
  have hClips : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |A (u,v) - A (u',v)| ≤ M * D * |u-u'| ∧
        |R (u,v) - R (u',v)| ≤ M * D * |u-u'| := by
    intro u hu' u' hu'' v hv'
    have h := (hMl _ (hj (u,v) ⟨hu',hv'⟩) _ (hj (u',v) ⟨hu'',hv'⟩)).trans
      (mul_le_mul_of_nonneg_left (hJlip u hu' u' hu'' v hv') hM)
    rw [hcf,hcf] at h
    rw [← mul_assoc] at h
    simpa only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hr1 : ContDiffOn ℝ 1 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hRreg : ContDiffOn ℝ 1 R Q :=
    ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) (hsol.2.2.2.1.of_le (by norm_num))).mul
      (Calc.contDiffOn_partialV hsol.2.1 (n := 1) hsol.2.2.2.2.1)).neg.div
      (contDiffOn_const.mul hr1) (fun p hp => mul_ne_zero (by norm_num) (hr p hp).ne')
  apply ctxHol_linear_rectangle_holder hv.le huLen hvLen hα0 hα1 hM (by positivity) (by positivity)
    (abs_nonneg k) hM hE (Calc.contDiffOn_partialU hsol.2.1 (n := 1) hsol.2.2.2.2.1).continuousOn
    hreg.1.continuousOn hRreg.continuousOn (fun p hp => (hsup p hp).1)
    (fun p hp => (hsup p hp).2) hφf (fun u hu u' hu' v hv => (hClips u hu u' hu' v hv).1)
    (fun u hu u' hu' v hv => (hClips u hu u' hu' v hv).2) hedge
  intro p hp
  have hd := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  rw [Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv)
    hsol.2.2.2.2.1 hp, (ctxHol_mixed_equations hsol hr).1 hp] at hd
  have heq := ctxHol_scalar_first_affine Q r φ p
  rw [hcf] at heq
  rw [heq] at hd
  exact hd

end CriticalCollapse.CtxHol
