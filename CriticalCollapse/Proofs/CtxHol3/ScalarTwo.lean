module

public import CriticalCollapse.Proofs.CtxHol3.Transport

@[expose] public section

namespace CriticalCollapse.CtxHol.Long

open Set CentreExt Loc4b ZClass MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: the complete null
word families satisfy the same uniform affine source-edge sup bound before
coordinate conversion. This exposes the quantitative inputs for Holder transport. -/
theorem ctxHol_levelTwo_null_word_bounds (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let S := (edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      (∀ d : Fin 2 → Bool, ∀ p ∈ Q,
        |((List.ofFn d).foldr (fun b g => Loc4b.pd Q b g) φ) p| ≤ C*(1+S)) ∧
      (∀ d : Fin 2 → Bool, ∀ p ∈ Q,
        |((List.ofFn d).foldr (fun b g => Loc4b.pd Q b g) (fun p => Real.log (Ω2 p))) p| ≤ C*(1+S)) ∧
      (∀ d : Fin 3 → Bool, ∀ p ∈ Q,
        |((List.ofFn d).foldr (fun b g => Loc4b.pd Q b g) r) p| ≤ C*(1+S)) := by
  obtain ⟨Cφ,hCφ,hφ⟩ := ctxHol_scalar_second_pure_sup_length r₀ k hr₀ ell (by linarith)
  obtain ⟨Cω,hCω,hω⟩ := ctxHol_omega_second_pure_sup_length r₀ k hr₀ ell (by linarith)
  obtain ⟨Cr,hCr,hr⟩ := ctxHol_radius_third_pure_sup_length r₀ k hr₀ ell (by linarith)
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let K := |k|
  let B := Cφ+Cω+Cr+W+2*K^2+K^2*(K^2+K)+1
  have hK0 : 0 ≤ K := abs_nonneg k
  have hR0 : 0 ≤ K^2*(K^2+K) := by positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hcφ : Cφ ≤ B := by dsimp [B]; linarith [sq_nonneg K]
  have hcω : Cω ≤ B := by dsimp [B]; linarith [sq_nonneg K]
  have hcr : Cr ≤ B := by dsimp [B]; linarith [sq_nonneg K]
  have hcW : W ≤ B := by dsimp [B]; linarith [sq_nonneg K]
  have hcO : 2*K^2 ≤ B := by dsimp [B]; linarith [sq_nonneg K]
  have hcR : K^2*(K^2+K) ≤ B := by dsimp [B]; linarith [sq_nonneg K]
  refine ⟨B,hB,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let E := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let S := E.toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := by have hh := hb.1; linarith
  have hK : K=k := abs_of_nonneg hk
  have hrpos : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hedge := ctxHol_edgeTwoSup_real_bounds hu hv hsol
  have hφp := hφ Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb S hS
    (fun u hu => (hedge.1 u hu).1) (fun v hv => (hedge.2 v hv).1)
  have hωp := hω Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
  have hrp := hr Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
  have hbig {c : ℝ} (hc : c ≤ B) : c*(1+S) ≤ B*(1+S) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have hsmall {c : ℝ} (hc : c ≤ B) : c ≤ B*(1+S) :=
    hc.trans (by nlinarith [mul_nonneg hB.le hS])
  have hFφ : ∀ p ∈ Q, |phiForcing Q r φ p| ≤ B*(1+S) := by
    intro p hp
    have hh := hWb _ (ctxHol_scalarJets_mem_of_base hu hv hsol hb hp).1
    change ‖phiForcing Q r φ p‖ ≤ W at hh
    have hh' : |phiForcing Q r φ p| ≤ W := by simpa only [Real.norm_eq_abs] using hh
    exact hh'.trans (hsmall hcW)
  have hFω : ∀ p ∈ Q, |omegaForcing Λ Q Ω2 φ p| ≤ B*(1+S) := by
    intro p hp
    obtain ⟨hΩ,_,hφ,_,_,_⟩ := ctxHol_base_null_bounds hu hv hsol hb hp
    have hΛ : |Λ/2| ≤ k := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hb.2.1]
    have hφu := hφ.1
    have hφv := hφ.2
    have hh : |omegaForcing Λ Q Ω2 φ p| ≤ 2*k^2 := by
      calc _ ≤ |partialU Q φ p| * |partialV Q φ p| + |Λ/2| * |Ω2 p| := by
             simpa only [omegaForcing,abs_neg,abs_mul] using
               abs_add_le (-(partialU Q φ p*partialV Q φ p)) (Λ/2*Ω2 p)
           _ ≤ k*k+k*k := by gcongr
           _ = _ := by ring
    exact hh.trans (hsmall (by simpa only [hK] using hcO))
  have hFR := ctxHol_radiusForcing_first_bound hu hv hsol hb
  have hFRU : ∀ p ∈ Q, |partialU Q (radiusForcing Λ Ω2 r) p| ≤ B*(1+S) :=
    fun p hp => (hFR p hp).1.trans (hsmall (by simpa only [hK] using hcR))
  have hFRV : ∀ p ∈ Q, |partialV Q (radiusForcing Λ Ω2 r) p| ≤ B*(1+S) :=
    fun p hp => (hFR p hp).2.trans (hsmall (by simpa only [hK] using hcR))
  have heq := ctxHol_mixed_equations hsol hrpos
  have hint := ctxHol_rectangle_closure_interior hu hv
  have hwordφ := ctxHol_wave_words_two hsol.2.1 hint hsol.2.2.2.2.1 heq.1
    (fun p hp => (hφp p hp).1.trans (hbig hcφ))
    (fun p hp => (hφp p hp).2.trans (hbig hcφ)) hFφ
  have hωC := (ctxHol_forcing_regular hsol hrpos).1
  have hwordω := ctxHol_wave_words_two hsol.2.1 hint hωC heq.2.1
    (fun p hp => (hωp p hp).1.trans (hbig hcω))
    (fun p hp => (hωp p hp).2.trans (hbig hcω)) hFω
  have hwordr := ctxHol_wave_words_three hsol.2.1 hint hsol.2.2.2.1 heq.2.2
    (fun p hp => (hrp p hp).1.trans (hbig hcr))
    (fun p hp => (hrp p hp).2.trans (hbig hcr)) hFRU hFRV
  exact ⟨hwordφ,hwordω,hwordr⟩

/-- Graph node CTX-HOL: the full
scalar transport jet is transversely Lipschitz with a constant affine in the
actual S_2. The uniform coefficient is chosen before all fields and edge data. -/
theorem ctxHol_scalarJetU_u_lipschitz (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ D : ℝ, 0 < D ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      ‖scalarJetU Q r φ (u,v)-scalarJetU Q r φ (u',v)‖ ≤
        D*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)* |u-u'| := by
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀ ell hell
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

/-- Graph node CTX-HOL: the full
scalar transport jet is transversely Lipschitz with a constant affine in the
actual S_2. The uniform coefficient is chosen before all fields and edge data. -/
theorem ctxHol_scalarJetV_v_lipschitz (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ D : ℝ, 0 < D ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      ‖scalarJetV Q r φ (u,v)-scalarJetV Q r φ (u,v')‖ ≤
        D*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)* |v-v'| := by
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀ ell hell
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

/-- Graph node CTX-HOL: pure second scalar u
Holder propagation with a uniform affine bound in S_2 and its tangential edge
Holder bound. Coefficient Lipschitz control is independent of the top-order sup,
so the estimate is linear rather than quadratic in S_2. -/
theorem ctxHol_scalar_second_u_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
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
  obtain ⟨D,hD,hJL⟩ := ctxHol_scalarJetU_u_lipschitz r₀ k hr₀ ell hell
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀ ell hell
  let a := Real.exp (M*ell)
  let b := ell^2*(L*N+M*D)*Real.exp (M*ell)+M*N*ell
  let C := a+b+M*ell
  have ha : 0 < a := Real.exp_pos (M*ell)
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
  have hh := ctxHol_linear_rectangle_holder hell hv.le huLen hvLen hα0 hα1 hM hL.le
    (by positivity : 0 ≤ M*D*(1+S)) (by positivity : 0 ≤ N*(1+S)) hM hE hf
    hreg.1.continuousOn hreg.2.1.continuousOn (fun p hp => (hsup p hp).1)
    (fun p hp => (hsup p hp).2) hfb hAl hRl hedge hd
  have haff := ctxHol_affine_two_sizes ha.le hb (by positivity : 0 ≤ M*ell) hS hE
  have hreal : (E+ell^2*(L*(N*(1+S))+M*D*(1+S)))*Real.exp (M*ell)+(M*(N*(1+S))+M)*ell ≤ C*(1+S+E) := by
    convert haff using 1
    dsimp [a,b,C]
    ring
  exact hh.trans (ENNReal.ofReal_le_ofReal hreal)

/-- Graph node CTX-HOL: pure second scalar v
Holder propagation with a uniform affine bound in S_2 and its tangential edge
Holder bound. Coefficient Lipschitz control is independent of the top-order sup,
so the estimate is linear rather than quadratic in S_2. -/
theorem ctxHol_scalar_second_v_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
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
  obtain ⟨D,hD,hJL⟩ := ctxHol_scalarJetV_v_lipschitz r₀ k hr₀ ell hell
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀ ell hell
  let a := Real.exp (M*ell)
  let b := ell^2*(L*N+M*D)*Real.exp (M*ell)+M*N*ell
  let C := a+b+M*ell
  have ha : 0 < a := Real.exp_pos (M*ell)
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
  have hh := ctxHol_linear_rectangle_holder_lipschitz_v hell hu.le huLen hvLen hα0 hα1 hM hL.le
    (by positivity : 0 ≤ M*D*(1+S)) (by positivity : 0 ≤ N*(1+S)) hM hE hf
    hreg.2.2.1.continuousOn hreg.2.2.2.continuousOn (fun p hp => (hsup p hp).1)
    (fun p hp => (hsup p hp).2) hfb
    (fun v hv v' hv' u hu => hAl v hv v' hv' u hu)
    (fun v hv v' hv' u hu => hRl v hv v' hv' u hu) hedge hd
  have haff := ctxHol_affine_two_sizes ha.le hb (by positivity : 0 ≤ M*ell) hS hE
  have hreal : (E+ell^2*(L*(N*(1+S))+M*D*(1+S)))*Real.exp (M*ell)+(M*(N*(1+S))+M)*ell ≤ C*(1+S+E) := by
    convert haff using 1
    dsimp [a,b,C]
    ring
  exact hh.trans (ENNReal.ofReal_le_ofReal hreal)

/-- Graph node CTX-HOL: the scalar
wave forcing, hence both mixed second scalar derivatives, has a uniform Holder
pair bound linear in the actual S_2 and independent of E_2. -/
theorem ctxHol_scalar_mixed_second_pairs (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ γ → γ ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ p ∈ Q, ∀ q ∈ Q,
      |partialU Q (partialV Q φ) p-partialU Q (partialV Q φ) q| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)*zDist p q^γ ∧
      |partialV Q (partialU Q φ) p-partialV Q (partialU Q φ) q| ≤
        C*(1+(edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ).toReal)*zDist p q^γ := by
  obtain ⟨M,hM,hMb,_⟩ := ctxHol_scalarCoefficients_uniform r₀ k hr₀
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀ ell hell
  let C := 1+2*(M*N+M)*ell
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
  have hpair := ctxHol_pair_of_partials hell huLen hvLen hγ0 hγ1 hB
    ((ctxHol_forcing_regular hsol hr).2.1.differentiableOn one_ne_zero)
    (fun p hp => (hder p hp).1) (fun p hp => (hder p hp).2)
  intro p hp q hq
  have hh : |phiForcing Q r φ p-phiForcing Q r φ q| ≤ C*(1+S)*zDist p q^γ := by
    have hc : 2*B*ell ≤ C*(1+S) := by dsimp [B,C]; nlinarith
    exact (hpair p hp q hq).trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (zDist_nonneg _ _) _))
  have heq := (ctxHol_mixed_equations hsol hr).1
  constructor
  · rw [heq hp,heq hq]; exact hh
  · rw [Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv) hsol.2.2.2.2.1 hp,
      Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv) hsol.2.2.2.2.1 hq,
      heq hp,heq hq]
    exact hh

/-- Graph node CTX-HOL: the complete
scalar level-two Holder size, including both pure and mixed words in the source
(rho,t) coordinates, is affine in the actual S_2 and E_2. The estimate holds at
every exponent below the edge exponent with the same uniform constant. -/
theorem ctxHol_scalar_levelTwo (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ γ → γ ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      c3xHolderDerivativeSize 2 γ (rhoTDomain Q) (pullbackRhoT φ) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cu,hCu,hU⟩ := ctxHol_scalar_second_u_holder r₀ k hr₀ ell hell
  obtain ⟨Cv,hCv,hV⟩ := ctxHol_scalar_second_v_holder r₀ k hr₀ ell hell
  obtain ⟨Cm,hCm,hM⟩ := ctxHol_scalar_mixed_second_pairs r₀ k hr₀ ell hell
  let B := ell*(Cu+Cv+Cm)
  have hB : 0 < B := by dsimp [B]; positivity
  have hCuB : Cu*ell ≤ B := by dsimp [B]; nlinarith
  have hCvB : Cv*ell ≤ B := by dsimp [B]; nlinarith
  have hCmB : Cm ≤ B := by dsimp [B]; nlinarith
  refine ⟨8*B,by positivity,?_⟩
  intro Λ α γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγα hα1 Ω2 r φ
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
    have hγ1 : γ ≤ 1 := hγα.trans hα1
    have heU : holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have heV : holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have hedge := ctxHol_edge_holder_pairs hu hv 2 hsol.2.2.2.2.1 hfin heU heV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have heUlower : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
        |partialU Q (partialU Q φ) (u,v₀)-partialU Q (partialU Q φ) (u',v₀)| ≤ (ell*E.toReal)* |u-u'| ^γ := by
      intro u hu u' hu'
      by_cases heq : u=u'
      · subst u'; simp only [sub_self,abs_zero]; positivity
      · have hw : |u-u'| ≤ ell := abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
        exact (hedge.1 u hu u' hu').trans (mul_le_mul_of_nonneg_left
          (ctxHol_rpow_lower (abs_nonneg _) hell hw hγ0 hγα hα1) hE0) |>.trans_eq (by ring)
    have heVlower : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
        |partialV Q (partialV Q φ) (u₀,v)-partialV Q (partialV Q φ) (u₀,v')| ≤ (ell*E.toReal)* |v-v'| ^γ := by
      intro v hv v' hv'
      by_cases heq : v=v'
      · subst v'; simp only [sub_self,abs_zero]; positivity
      · have hw : |v-v'| ≤ ell := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
        exact (hedge.2 v hv v' hv').trans (mul_le_mul_of_nonneg_left
          (ctxHol_rpow_lower (abs_nonneg _) hell hw hγ0 hγα hα1) hE0) |>.trans_eq (by ring)
    let T := 1+S.toReal+E.toReal
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hu0 := hU Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb (ell*E.toReal) (by positivity) heUlower
    have hv0 := hV Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb (ell*E.toReal) (by positivity) heVlower
    have hup := ctxHol_pair_of_holder_bound (mul_nonneg hB.le hT)
      (hu0.trans (ENNReal.ofReal_le_ofReal (show Cu*(1+S.toReal+ell*E.toReal) ≤ B*T by
        have hlen : 1+S.toReal+ell*E.toReal ≤ ell*T := by dsimp [T]; nlinarith
        exact (mul_le_mul_of_nonneg_left hlen hCu.le).trans (by nlinarith only [mul_le_mul_of_nonneg_right hCuB hT]))))
    have hvp := ctxHol_pair_of_holder_bound (mul_nonneg hB.le hT)
      (hv0.trans (ENNReal.ofReal_le_ofReal (show Cv*(1+S.toReal+ell*E.toReal) ≤ B*T by
        have hlen : 1+S.toReal+ell*E.toReal ≤ ell*T := by dsimp [T]; nlinarith
        exact (mul_le_mul_of_nonneg_left hlen hCv.le).trans (by nlinarith only [mul_le_mul_of_nonneg_right hCvB hT]))))
    have hmix := hM Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb
    have hsmall : Cm*(1+S.toReal) ≤ B*T := mul_le_mul hCmB (by dsimp [T]; linarith) (by positivity) hB.le
    have hwords : ∀ d : Fin 2 → Bool, ∀ p ∈ Q, ∀ q ∈ Q,
        |((List.ofFn d).foldr (fun b g => pd Q b g) φ) p-
          ((List.ofFn d).foldr (fun b g => pd Q b g) φ) q| ≤ B*T*zDist p q^γ := by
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
    have hs := ctxHol_holderSize_of_null_pairs hsol.2.1 2 hsol.2.2.2.2.1 (mul_nonneg hB.le hT) hγ0 hγ1 hwords
    have he : ENNReal.ofReal (8*(B*T)) = ENNReal.ofReal (8*B)*(1+S+E) := by
      rw [← mul_assoc,ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    have hs' : c3xHolderDerivativeSize 2 γ (rhoTDomain Q) (pullbackRhoT φ) ≤ ENNReal.ofReal (8*(B*T)) := by
      simpa only [show (2:ℝ)^(2+1)=8 by norm_num] using hs
    rwa [he] at hs'

/-- Graph node CTX-HOL: both pure
second scalar seminorms are affine in the actual S_2 and E_2 at every exponent
below the edge exponent. This supplies the geometric level-two transport inputs. -/
theorem ctxHol_scalar_second_lower_exponent (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α γ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    0 ≤ γ → γ ≤ α → α ≤ 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      holderSemi γ Q (partialU Q (partialU Q φ)) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) ∧
      holderSemi γ Q (partialV Q (partialV Q φ)) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cu,hCu,hU⟩ := ctxHol_scalar_second_u_holder r₀ k hr₀ ell hell
  obtain ⟨Cv,hCv,hV⟩ := ctxHol_scalar_second_v_holder r₀ k hr₀ ell hell
  let B := ell*(Cu+Cv)
  have hB : 0 < B := by dsimp [B]; positivity
  have hCuB : Cu*ell ≤ B := by dsimp [B]; nlinarith
  have hCvB : Cv*ell ≤ B := by dsimp [B]; nlinarith
  refine ⟨B,hB,?_⟩
  intro Λ α γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγα hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let E := edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ
  have hSfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  by_cases hfin : E=⊤
  · have hc : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.mpr hB).ne'
    constructor <;> change _ ≤ ENNReal.ofReal B*(1+S+E)
    all_goals simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    have hγ1 : γ ≤ 1 := hγα.trans hα1
    have heU : holderSemi1 α (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have heV : holderSemi1 α (Icc v₀ v₁) (iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
    have hedge := ctxHol_edge_holder_pairs hu hv 2 hsol.2.2.2.2.1 hfin heU heV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have heUlower : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
        |partialU Q (partialU Q φ) (u,v₀)-partialU Q (partialU Q φ) (u',v₀)| ≤ (ell*E.toReal)* |u-u'| ^γ := by
      intro u hu u' hu'
      by_cases heq : u=u'
      · subst u'; simp only [sub_self,abs_zero]; positivity
      · have hw : |u-u'| ≤ ell := abs_le.mpr ⟨by linarith [hu.1,hu.2,hu'.1,hu'.2],by linarith [hu.1,hu.2,hu'.1,hu'.2]⟩
        exact (hedge.1 u hu u' hu').trans (mul_le_mul_of_nonneg_left
          (ctxHol_rpow_lower (abs_nonneg _) hell hw hγ0 hγα hα1) hE0) |>.trans_eq (by ring)
    have heVlower : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
        |partialV Q (partialV Q φ) (u₀,v)-partialV Q (partialV Q φ) (u₀,v')| ≤ (ell*E.toReal)* |v-v'| ^γ := by
      intro v hv v' hv'
      by_cases heq : v=v'
      · subst v'; simp only [sub_self,abs_zero]; positivity
      · have hw : |v-v'| ≤ ell := abs_le.mpr ⟨by linarith [hv.1,hv.2,hv'.1,hv'.2],by linarith [hv.1,hv.2,hv'.1,hv'.2]⟩
        exact (hedge.2 v hv v' hv').trans (mul_le_mul_of_nonneg_left
          (ctxHol_rpow_lower (abs_nonneg _) hell hw hγ0 hγα hα1) hE0) |>.trans_eq (by ring)
    let T := 1+S.toReal+E.toReal
    have hT : 0 ≤ T := by dsimp [T]; positivity
    have hu0 := hU Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb (ell*E.toReal) (by positivity) heUlower
    have hv0 := hV Λ γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγ1 Ω2 r φ hsol hb (ell*E.toReal) (by positivity) heVlower
    have he : ENNReal.ofReal (B*T) = ENNReal.ofReal B*(1+S+E) := by
      rw [ENNReal.ofReal_mul hB.le]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    rw [← he]
    exact ⟨hu0.trans (ENNReal.ofReal_le_ofReal (show Cu*(1+S.toReal+ell*E.toReal) ≤ B*T by
        have hlen : 1+S.toReal+ell*E.toReal ≤ ell*T := by dsimp [T]; nlinarith
        exact (mul_le_mul_of_nonneg_left hlen hCu.le).trans (by nlinarith only [mul_le_mul_of_nonneg_right hCuB hT]))),
      hv0.trans (ENNReal.ofReal_le_ofReal (show Cv*(1+S.toReal+ell*E.toReal) ≤ B*T by
        have hlen : 1+S.toReal+ell*E.toReal ≤ ell*T := by dsimp [T]; nlinarith
        exact (mul_le_mul_of_nonneg_left hlen hCv.le).trans (by nlinarith only [mul_le_mul_of_nonneg_right hCvB hT])))⟩

end CriticalCollapse.CtxHol.Long
