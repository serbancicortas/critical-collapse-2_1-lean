module

public import CriticalCollapse.Proofs.CtxHol2.CoefficientLip
public import CriticalCollapse.Proofs.CtxHol2.JetDerivative
public import CriticalCollapse.Proofs.CtxHol2.TopDerivatives

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: two independent edge
sizes enter affinely, with a constant fixed before both sizes. -/
theorem ctxHol_affine_two_sizes {a b c S E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hS : 0 ≤ S) (hE : 0 ≤ E) :
    a*E+b*(1+S)+c ≤ (a+b+c)*(1+S+E) := by
  calc _ = a*E+b*(1+S)+c*1 := by ring
       _ ≤ a*(1+S+E)+b*(1+S+E)+c*(1+S+E) :=
         add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith) ha)
           (mul_le_mul_of_nonneg_left (by linarith) hb))
           (mul_le_mul_of_nonneg_left (by linarith) hc)
       _ = _ := by ring

/-- Graph node CTX-HOL: pure second scalar u
Holder propagation with a uniform affine bound in S_2 and its tangential edge
Holder bound. Coefficient Lipschitz control is independent of the top-order sup,
so the estimate is linear rather than quadratic in S_2. -/
theorem ctxHol_scalar_second_u_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ E : ℝ, 0 ≤ E →
    (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      |partialU Q (partialU Q φ) (u,v₀)-partialU Q (partialU Q φ) (u',v₀)| ≤ E* |u-u'| ^α) →
      ZClass.holderSemi α Q (partialU Q (partialU Q φ)) ≤
        ENNReal.ofReal (C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal+E)) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_scalarCoefficients_uniform r₀ k hr₀
  obtain ⟨L,hL,hAL⟩ := ctxHol_scalarA_u_lipschitz r₀ k hr₀
  obtain ⟨D,hD,hJL⟩ := ctxHol_scalarJetU_u_lipschitz r₀ k hr₀
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀
  let a := Real.exp M
  let b := (L*N+M*D)*Real.exp M+M*N
  let C := a+b+M
  have ha : 0 < a := Real.exp_pos M
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hbase E hE hedge
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  let A := fun p => -(partialV Q r p/(2*r p))
  let R := phiSourceU Q r φ
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hbase.2.2.1 p hp)
  have hj : ∀ p ∈ Q, scalarJetU Q r φ p ∈ scalarJetBox r₀ k :=
    fun p hp => (ctxHol_scalarJets_mem_of_base hu hv hsol hbase hp).1
  have hec (p : ℝ × ℝ) : scalarCoefficients (scalarJetU Q r φ p)=(A p,R p) := ctxHol_scalarJetU_coefficients Q r φ p
  have hsup : ∀ p ∈ Q, |A p| ≤ M ∧ |R p| ≤ M := by
    intro p hp
    have hh := hMb _ (hj p hp)
    rw [hec] at hh
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp hh
  have hRl : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |R (u,v)-R (u',v)| ≤ (M*D*(1+S))* |u-u'| := by
    intro u hu' u' hu'' v hv'
    have hh := (hMl _ (hj (u,v) ⟨hu',hv'⟩) _ (hj (u',v) ⟨hu'',hv'⟩)).trans
      (mul_le_mul_of_nonneg_left (hJL Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hbase u hu' u' hu'' v hv') hM)
    rw [hec,hec] at hh
    have hs := (norm_prod_le_iff.mp hh).2
    simpa only [Prod.snd_sub,Real.norm_eq_abs,mul_assoc] using hs
  have hAl := (hAL Λ u₀ u₁ v₀ v₁ hu hv Ω2 r φ hsol hbase).2
  have ht := (hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hbase).1
  have hfb : ∀ p ∈ Q, |partialU Q (partialU Q φ) p| ≤ N*(1+S) := by
    intro p hp
    simpa [Q,List.ofFn_succ,Loc4b.pd] using ht ![true,true] p hp
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hf : ContinuousOn (partialU Q (partialU Q φ)) Q :=
    (GGGou2.contDiffOn_iterate_partialU hsol.2.1 2 0 (by simpa [Q] using hsol.2.2.2.2.1)).continuousOn
  have hd0 := (ctxHol_wave_top_transverse hu hv 1 hsol.2.1 hsol.2.2.2.2.1 hsol.2.2.2.2.1
    (ctxHol_forcing_regular hsol hr).2.1 (ctxHol_mixed_equations hsol hr).1).1
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hd0
  have hd : ∀ p ∈ Q, HasDerivWithinAt (fun v => partialU Q (partialU Q φ) (p.1,v))
      (A p*partialU Q (partialU Q φ) p+R p) (Icc v₀ v₁) p.2 := by
    intro p hp
    have hh := hd0 p hp
    rw [ctxHol_phiForcing_partialU hsol hr hp] at hh
    exact hh
  have hh := ctxHol_linear_rectangle_holder hv.le huLen hvLen hα0 hα1 hM hL.le
    (by positivity : 0 ≤ M*D*(1+S)) (by positivity : 0 ≤ N*(1+S)) hM hE hf
    hreg.1.continuousOn hreg.2.1.continuousOn (fun p hp => (hsup p hp).1)
    (fun p hp => (hsup p hp).2) hfb hAl hRl hedge hd
  have haff := ctxHol_affine_two_sizes ha.le hb hM hS hE
  have hreal : (E+L*(N*(1+S))+M*D*(1+S))*Real.exp M+(M*(N*(1+S))+M) ≤ C*(1+S+E) := by
    convert haff using 1
    dsimp [a,b,C]
    ring
  exact hh.trans (ENNReal.ofReal_le_ofReal hreal)

/-- Graph node CTX-HOL: pure second scalar v
Holder propagation with a uniform affine bound in S_2 and its tangential edge
Holder bound. Coefficient Lipschitz control is independent of the top-order sup,
so the estimate is linear rather than quadratic in S_2. -/
theorem ctxHol_scalar_second_v_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ E : ℝ, 0 ≤ E →
    (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |partialV Q (partialV Q φ) (u₀,v)-partialV Q (partialV Q φ) (u₀,v')| ≤ E* |v-v'| ^α) →
      ZClass.holderSemi α Q (partialV Q (partialV Q φ)) ≤
        ENNReal.ofReal (C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal+E)) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_scalarCoefficients_uniform r₀ k hr₀
  obtain ⟨L,hL,hAL⟩ := ctxHol_scalarA_v_lipschitz r₀ k hr₀
  obtain ⟨D,hD,hJL⟩ := ctxHol_scalarJetV_v_lipschitz r₀ k hr₀
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀
  let a := Real.exp M
  let b := (L*N+M*D)*Real.exp M+M*N
  let C := a+b+M
  have ha : 0 < a := Real.exp_pos M
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hbase E hE hedge
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  let A := fun p => -(partialU Q r p/(2*r p))
  let R := phiSourceV Q r φ
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hbase.2.2.1 p hp)
  have hj : ∀ p ∈ Q, scalarJetV Q r φ p ∈ scalarJetBox r₀ k :=
    fun p hp => (ctxHol_scalarJets_mem_of_base hu hv hsol hbase hp).2
  have hec (p : ℝ × ℝ) : scalarCoefficients (scalarJetV Q r φ p)=(A p,R p) := ctxHol_scalarJetV_coefficients Q r φ p
  have hsup : ∀ p ∈ Q, |A p| ≤ M ∧ |R p| ≤ M := by
    intro p hp
    have hh := hMb _ (hj p hp)
    rw [hec] at hh
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp hh
  have hRl : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      |R (u,v)-R (u,v')| ≤ (M*D*(1+S))*|v-v'| := by
    intro v hv' v' hv'' u hu'
    have hh := (hMl _ (hj (u,v) ⟨hu',hv'⟩) _ (hj (u,v') ⟨hu',hv''⟩)).trans
      (mul_le_mul_of_nonneg_left (hJL Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hbase v hv' v' hv'' u hu') hM)
    rw [hec,hec] at hh
    have hs := (norm_prod_le_iff.mp hh).2
    simpa only [Prod.snd_sub,Real.norm_eq_abs,mul_assoc] using hs
  have hAl := (hAL Λ u₀ u₁ v₀ v₁ hu hv Ω2 r φ hsol hbase).2
  have ht := (hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hbase).1
  have hfb : ∀ p ∈ Q, |partialV Q (partialV Q φ) p| ≤ N*(1+S) := by
    intro p hp
    simpa [Q,List.ofFn_succ,Loc4b.pd] using ht ![false,false] p hp
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hf : ContinuousOn (partialV Q (partialV Q φ)) Q :=
    (Calc.contDiffOn_iterate_partialV hsol.2.1 2 0 (by simpa [Q] using hsol.2.2.2.2.1)).continuousOn
  have hd0 := (ctxHol_wave_top_transverse hu hv 1 hsol.2.1 hsol.2.2.2.2.1 hsol.2.2.2.2.1
    (ctxHol_forcing_regular hsol hr).2.1 (ctxHol_mixed_equations hsol hr).1).2
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hd0
  have hd : ∀ p ∈ Q, HasDerivWithinAt (fun u => partialV Q (partialV Q φ) (u,p.2))
      (A p*partialV Q (partialV Q φ) p+R p) (Icc u₀ u₁) p.1 := by
    intro p hp
    have hh := hd0 p hp
    rw [ctxHol_phiForcing_partialV hsol hr (ctxHol_rectangle_closure_interior hu hv) hp] at hh
    exact hh
  have hwidth {x y : ℝ} (hx : x ∈ Icc v₀ v₁) (hy : y ∈ Icc v₀ v₁) : |x-y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩
  have hh := ctxHol_linear_rectangle_holder_v hu.le huLen hvLen hα0 hα1 hM hL.le
    (by positivity : 0 ≤ M*D*(1+S)) (by positivity : 0 ≤ N*(1+S)) hM hE hf
    hreg.2.2.1.continuousOn hreg.2.2.2.continuousOn (fun p hp => (hsup p hp).1)
    (fun p hp => (hsup p hp).2) hfb
    (fun v hv v' hv' u hu => (hAl v hv v' hv' u hu).trans
      (ctxHol_lipschitz_to_holder hα1 hL.le (hwidth hv hv')))
    (fun v hv v' hv' u hu => (hRl v hv v' hv' u hu).trans
      (ctxHol_lipschitz_to_holder hα1 (by positivity) (hwidth hv hv'))) hedge hd
  have haff := ctxHol_affine_two_sizes ha.le hb hM hS hE
  have hreal : (E+L*(N*(1+S))+M*D*(1+S))*Real.exp M+(M*(N*(1+S))+M) ≤ C*(1+S+E) := by
    convert haff using 1
    dsimp [a,b,C]
    ring
  exact hh.trans (ENNReal.ofReal_le_ofReal hreal)

end CriticalCollapse.CtxHol
