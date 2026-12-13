module

public import CriticalCollapse.Proofs.CtxHol2.LevelTwoSup

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set

/-- Graph node CTX-HOL: component bounds
control the finite maximum norm of a seven-slot jet. -/
theorem ctxHol_vector7_bound {a b c d e f g T : ℝ} (hT : 0 ≤ T)
    (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T)
    (he : |e| ≤ T) (hf : |f| ≤ T) (hg : |g| ≤ T) :
    ‖(![a,b,c,d,e,f,g] : ScalarJet)‖ ≤ T := by
  apply (pi_norm_le_iff_of_nonneg hT).mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg

/-- Graph node CTX-HOL: the transverse derivative
of the full scalar transport jet uses second scalar and third radius words,
which are available at exactly the source classical regularity. -/
theorem ctxHol_scalarJetU_derivative {Λ u₀ u₁ v₀ v₁ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    HasDerivWithinAt (fun u => scalarJetU Q r φ (u,p.2))
      ![partialU Q r p,partialU Q (partialU Q r) p,partialU Q (partialV Q r) p,
        partialU Q (partialU Q φ) p,partialU Q (partialV Q φ) p,
        partialU Q (partialU Q (partialU Q r)) p,partialU Q (partialU Q (partialV Q r)) p]
      (Icc u₀ u₁) p.1 := by
  dsimp only
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hQ := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hru2 := Calc.contDiffOn_partialU hQ (n := 2) hsol.2.2.2.1
  have hrv2 := Calc.contDiffOn_partialV hQ (n := 2) hsol.2.2.2.1
  have hd0 := Calc.hasDerivWithinAt_slice_partialU hp.2 (hr2.differentiableOn (by norm_num) p hp)
  have hd1 := Calc.hasDerivWithinAt_slice_partialU hp.2 (hru2.differentiableOn (by norm_num) p hp)
  have hd2 := Calc.hasDerivWithinAt_slice_partialU hp.2 (hrv2.differentiableOn (by norm_num) p hp)
  have hd3 := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialU hQ (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  have hd4 := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialV hQ (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  have hd5 := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialU hQ (n := 1) hru2).differentiableOn one_ne_zero p hp)
  have hd6 := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialU hQ (n := 1) hrv2).differentiableOn one_ne_zero p hp)
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · simpa [scalarJetU] using hd0
  · simpa [scalarJetU] using hd1
  · simpa [scalarJetU] using hd2
  · simpa [scalarJetU] using hd3
  · simpa [scalarJetU] using hd4
  · simpa [scalarJetU] using hd5
  · simpa [scalarJetU] using hd6

/-- Graph node CTX-HOL: the full
scalar transport jet is transversely Lipschitz with a constant affine in the
actual S_2. The uniform coefficient is chosen before all fields and edge data. -/
theorem ctxHol_scalarJetU_u_lipschitz (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ D : ℝ, 0 < D ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      ‖scalarJetU Q r φ (u,v)-scalarJetU Q r φ (u',v)‖ ≤
        D*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)* |u-u'| := by
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀
  let D := 1+|k|+N
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have ht := hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
  have hkD : k ≤ D*(1+S) := by
    have hh : k ≤ D := by dsimp [D]; linarith [le_abs_self k]
    exact hh.trans (by nlinarith [mul_nonneg hD.le hS])
  have hND : N*(1+S) ≤ D*(1+S) :=
    mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [abs_nonneg k]) (by positivity)
  have hbd : ∀ p ∈ Q,
      ‖(![partialU Q r p,partialU Q (partialU Q r) p,partialU Q (partialV Q r) p,
        partialU Q (partialU Q φ) p,partialU Q (partialV Q φ) p,
        partialU Q (partialU Q (partialU Q r)) p,partialU Q (partialU Q (partialV Q r)) p] : ScalarJet)‖ ≤ D*(1+S) := by
    intro p hp
    obtain ⟨_,_,_,_,hr1,hr2⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
    have hφUU : |partialU Q (partialU Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.1 ![true,true] p hp
    have hφUV : |partialU Q (partialV Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.1 ![true,false] p hp
    have hrUUU : |partialU Q (partialU Q (partialU Q r)) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.2.2 ![true,true,true] p hp
    have hrUUV : |partialU Q (partialU Q (partialV Q r)) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.2.2 ![true,true,false] p hp
    exact ctxHol_vector7_bound (by positivity) (hr1.1.trans hkD) (hr2.1.trans hkD) (hr2.2.1.trans hkD)
      (hφUU.trans hND) (hφUV.trans hND) (hrUUU.trans hND) (hrUUV.trans hND)
  intro u hu' u' hu'' v hv'
  have hm := (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => scalarJetU Q r φ (u,v))
    (f' := fun u => (![partialU Q r (u,v),partialU Q (partialU Q r) (u,v),partialU Q (partialV Q r) (u,v),
      partialU Q (partialU Q φ) (u,v),partialU Q (partialV Q φ) (u,v),
      partialU Q (partialU Q (partialU Q r)) (u,v),partialU Q (partialU Q (partialV Q r)) (u,v)] : ScalarJet))
    (C := D*(1+S)) (fun u hu => ctxHol_scalarJetU_derivative hsol ⟨hu,hv'⟩)
    (fun u hu => hbd (u,v) ⟨hu,hv'⟩) hu'' hu'
  simpa only [Real.norm_eq_abs] using hm

/-- Graph node CTX-HOL: the transverse derivative
of the full scalar transport jet uses second scalar and third radius words,
which are available at exactly the source classical regularity. -/
theorem ctxHol_scalarJetV_derivative {Λ u₀ u₁ v₀ v₁ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    {p : ℝ × ℝ} (hp : p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    HasDerivWithinAt (fun v => scalarJetV Q r φ (p.1,v))
      ![partialV Q r p,partialV Q (partialV Q r) p,partialV Q (partialU Q r) p,
        partialV Q (partialV Q φ) p,partialV Q (partialU Q φ) p,
        partialV Q (partialV Q (partialV Q r)) p,partialV Q (partialV Q (partialU Q r)) p]
      (Icc v₀ v₁) p.2 := by
  dsimp only
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hQ := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hru2 := Calc.contDiffOn_partialV hQ (n := 2) hsol.2.2.2.1
  have hrv2 := Calc.contDiffOn_partialU hQ (n := 2) hsol.2.2.2.1
  have hd0 := Calc.hasDerivWithinAt_slice_partialV hp.1 (hr2.differentiableOn (by norm_num) p hp)
  have hd1 := Calc.hasDerivWithinAt_slice_partialV hp.1 (hru2.differentiableOn (by norm_num) p hp)
  have hd2 := Calc.hasDerivWithinAt_slice_partialV hp.1 (hrv2.differentiableOn (by norm_num) p hp)
  have hd3 := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialV hQ (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  have hd4 := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialU hQ (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  have hd5 := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialV hQ (n := 1) hru2).differentiableOn one_ne_zero p hp)
  have hd6 := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialV hQ (n := 1) hrv2).differentiableOn one_ne_zero p hp)
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · simpa [scalarJetV] using hd0
  · simpa [scalarJetV] using hd1
  · simpa [scalarJetV] using hd2
  · simpa [scalarJetV] using hd3
  · simpa [scalarJetV] using hd4
  · simpa [scalarJetV] using hd5
  · simpa [scalarJetV] using hd6

/-- Graph node CTX-HOL: the full
scalar transport jet is transversely Lipschitz with a constant affine in the
actual S_2. The uniform coefficient is chosen before all fields and edge data. -/
theorem ctxHol_scalarJetV_v_lipschitz (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ D : ℝ, 0 < D ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      ‖scalarJetV Q r φ (u,v)-scalarJetV Q r φ (u,v')‖ ≤
        D*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)* |v-v'| := by
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀
  let D := 1+|k|+N
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have ht := hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
  have hkD : k ≤ D*(1+S) := by
    have hh : k ≤ D := by dsimp [D]; linarith [le_abs_self k]
    exact hh.trans (by nlinarith [mul_nonneg hD.le hS])
  have hND : N*(1+S) ≤ D*(1+S) :=
    mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [abs_nonneg k]) (by positivity)
  have hbd : ∀ p ∈ Q,
      ‖(![partialV Q r p,partialV Q (partialV Q r) p,partialV Q (partialU Q r) p,
        partialV Q (partialV Q φ) p,partialV Q (partialU Q φ) p,
        partialV Q (partialV Q (partialV Q r)) p,partialV Q (partialV Q (partialU Q r)) p] : ScalarJet)‖ ≤ D*(1+S) := by
    intro p hp
    obtain ⟨_,_,_,_,hr1,hr2⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
    have hφUU : |partialV Q (partialV Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.1 ![false,false] p hp
    have hφUV : |partialV Q (partialU Q φ) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.1 ![false,true] p hp
    have hrUUU : |partialV Q (partialV Q (partialV Q r)) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.2.2 ![false,false,false] p hp
    have hrUUV : |partialV Q (partialV Q (partialU Q r)) p| ≤ N*(1+S) := by simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.2.2 ![false,false,true] p hp
    exact ctxHol_vector7_bound (by positivity) (hr1.2.trans hkD) (hr2.2.2.2.trans hkD) (hr2.2.2.1.trans hkD)
      (hφUU.trans hND) (hφUV.trans hND) (hrUUU.trans hND) (hrUUV.trans hND)
  intro v hv' v' hv'' u hu'
  have hm := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => scalarJetV Q r φ (u,v))
    (f' := fun v => (![partialV Q r (u,v),partialV Q (partialV Q r) (u,v),partialV Q (partialU Q r) (u,v),
      partialV Q (partialV Q φ) (u,v),partialV Q (partialU Q φ) (u,v),
      partialV Q (partialV Q (partialV Q r)) (u,v),partialV Q (partialV Q (partialU Q r)) (u,v)] : ScalarJet))
    (C := D*(1+S)) (fun v hv => ctxHol_scalarJetV_derivative hsol ⟨hu',hv⟩)
    (fun v hv => hbd (u,v) ⟨hu',hv⟩) hv'' hv'
  simpa only [Real.norm_eq_abs] using hm

end CriticalCollapse.CtxHol
