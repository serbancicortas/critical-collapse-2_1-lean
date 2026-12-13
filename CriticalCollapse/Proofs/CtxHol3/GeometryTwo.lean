module

public import CriticalCollapse.Proofs.CtxHol3.Sources

@[expose] public section

namespace CriticalCollapse.CtxHol.Long

open Set CentreExt Loc4b ZClass MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: the
pure second u log lapse derivative satisfies the actual level-two affine
source-edge Holder estimate, uniformly before the exponent and every field.
The transverse scalar coefficient is controlled with no top-order factor. -/
theorem ctxHol_omega_second_u_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let ω := fun p => Real.log (Ω2 p)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      holderSemi (α-1/2) Q (partialU Q (partialU Q ω)) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cp,hCp,hPhi⟩ := ctxHol_scalar_second_lower_exponent r₀ k hr₀ ell hell
  obtain ⟨M,D,hM,hD,hSource⟩ := ctxHol_omegaSecondSourceU_bounds r₀ k hr₀ ell hell
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀ ell hell
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let a := 1+ell*|k| *Cp
  let b := ell*|k| *Cp+ell^2*(W*N+M*D)+ell*(|k| *N+M)
  let C := a+b
  have ha : 0 < a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let E := edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ
  have hSfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  by_cases hfin : E=⊤
  · change _ ≤ ENNReal.ofReal C*(1+S+E)
    have hc : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    let γ := α-1/2
    let T := 1+S.toReal+E.toReal
    have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
    have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
    have hγα : γ ≤ α := by dsimp [γ]; linarith
    have hk : 0 ≤ k := by have hh := hb.1; linarith
    have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
    have hlo := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
    have ht := hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
    have hφUU : ∀ p ∈ Q, |partialU Q (partialU Q φ) p| ≤ N*(1+S.toReal) := by
      intro p hp; simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.1 ![true,true] p hp
    have hωUU : ∀ p ∈ Q, |partialU Q (partialU Q ω) p| ≤ N*(1+S.toReal) := by
      intro p hp; simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using ht.2.1 ![true,true] p hp
    have hF : ∀ p ∈ Q, |phiForcing Q r φ p| ≤ W := by
      intro p hp
      have hh := hWb _ (ctxHol_scalarJets_mem_of_base hu hv hsol hb hp).1
      change ‖phiForcing Q r φ p‖ ≤ W at hh
      simpa only [Real.norm_eq_abs] using hh
    have hPVlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
        |partialV Q φ (u,v)-partialV Q φ (u',v)| ≤ W* |u-u'| := by
      intro u hu' u' hu'' v hv'
      have hm := (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => partialV Q φ (u,v)) (f' := fun u => phiForcing Q r φ (u,v)) (C := W)
        (fun u hu => by
          have hh := Calc.hasDerivWithinAt_slice_partialU hv'
            ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero (u,v) ⟨hu,hv'⟩)
          rw [(ctxHol_mixed_equations hsol hr).1 ⟨hu,hv'⟩] at hh
          exact hh)
        (fun u hu => by simpa only [Real.norm_eq_abs] using hF (u,v) ⟨hu,hv'⟩) hu'' hu'
      simpa only [Real.norm_eq_abs] using hm
    have he (A : ℝ) (hA : 0 ≤ A) : ENNReal.ofReal (A*T)=ENNReal.ofReal A*(1+S+E) := by
      rw [ENNReal.ofReal_mul hA]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    have hp := (hPhi Λ α γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγα hα1.le Ω2 r φ hsol hb).1
    change holderSemi γ Q (partialU Q (partialU Q φ)) ≤ ENNReal.ofReal Cp*(1+S+E) at hp
    rw [← he Cp hCp.le] at hp
    have hpp := ctxHol_pair_of_holder_bound (by dsimp [T]; positivity : 0 ≤ Cp*T) hp
    have hsrc := hSource Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
    let R := partialU Q (omegaForcing Λ Q Ω2 φ)
    have hReq (p : ℝ × ℝ) (hp : p ∈ Q) :
        R p=(-partialV Q φ p)*partialU Q (partialU Q φ) p+omegaSecondSourceU Λ Q Ω2 r φ p := by
      change partialU Q (omegaForcing Λ Q Ω2 φ) p = _
      rw [ctxHol_omegaForcing_partialU hsol hr hp]
      dsimp [omegaSecondSourceU]
      ring
    have hRb : ∀ p ∈ Q, |R p| ≤ (k*N+M)*(1+S.toReal) := by
      intro p hp
      rw [hReq p hp]
      have hxp := hφUU p hp
      have hbp := hsrc.1 p hp
      calc _ ≤ |partialV Q φ p| * |partialU Q (partialU Q φ) p|+|omegaSecondSourceU Λ Q Ω2 r φ p| := by
             simpa only [abs_mul,abs_neg] using abs_add_le ((-partialV Q φ p)*partialU Q (partialU Q φ) p) (omegaSecondSourceU Λ Q Ω2 r φ p)
           _ ≤ k*(N*(1+S.toReal))+M := by gcongr; exact (hlo p hp).2.2.1.2
           _ ≤ _ := by nlinarith [mul_nonneg hM hS0]
    have hRl : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
        |R (u,v)-R (u',v)| ≤ (k*Cp*T+ell*(W*N+M*D)*(1+S.toReal))* |u-u'| ^γ := by
      intro u hu' u' hu'' v hv'
      have hw : |u-u'| ≤ ell := abs_le.mpr ⟨by linarith [hu'.1,hu'.2,hu''.1,hu''.2],by linarith [hu'.1,hu'.2,hu''.1,hu''.2]⟩
      have hAd : |(-partialV Q φ (u,v))-(-partialV Q φ (u',v))| ≤ (W*ell)* |u-u'| ^γ := by
        have heq : (-partialV Q φ (u,v))-(-partialV Q φ (u',v))=-(partialV Q φ (u,v)-partialV Q φ (u',v)) := by ring
        rw [heq,abs_neg]
        exact (hPVlip u hu' u' hu'' v hv').trans (ctxHol_lipschitz_to_holder hell hγ0 hγ1 hW hw)
      have hBd := (hsrc.2 u hu' u' hu'' v hv').trans
        (ctxHol_lipschitz_to_holder hell hγ0 hγ1 (by positivity : 0 ≤ M*D*(1+S.toReal)) hw)
      have hh := ctxHol_affine_difference (f := partialU Q (partialU Q φ) (u,v))
        (by simpa only [abs_neg] using (hlo (u,v) ⟨hu',hv'⟩).2.2.1.2)
        (hφUU (u',v) ⟨hu'',hv'⟩) hAd hBd
      rw [← hReq (u,v) ⟨hu',hv'⟩,← hReq (u',v) ⟨hu'',hv'⟩] at hh
      have hx : |partialU Q (partialU Q φ) (u,v)-partialU Q (partialU Q φ) (u',v)| ≤ Cp*T* |u-u'| ^γ := by
        simpa [zDist,Real.sqrt_sq_eq_abs] using hpp (u,v) ⟨hu',hv'⟩ (u',v) ⟨hu'',hv'⟩
      calc _ ≤ k* |partialU Q (partialU Q φ) (u,v)-partialU Q (partialU Q φ) (u',v)|+
          ((W*ell)*(N*(1+S.toReal))+(M*D*(1+S.toReal))*ell)* |u-u'| ^γ := hh
           _ ≤ k*(Cp*T* |u-u'| ^γ)+((W*ell)*(N*(1+S.toReal))+(M*D*(1+S.toReal))*ell)* |u-u'| ^γ := by gcongr
           _ = _ := by ring
    have hωC := (ctxHol_forcing_regular hsol hr).1
    have hreg := (ctxHol_forcing_regular hsol hr).2.2.1
    have hf : ContinuousOn (partialU Q (partialU Q ω)) Q :=
      (GGGou2.contDiffOn_iterate_partialU hsol.2.1 2 0 (by simpa [Q,ω] using hωC)).continuousOn
    have hd0 := (ctxHol_wave_top_transverse hu hv 1 hsol.2.1 hωC hωC hreg (ctxHol_mixed_equations hsol hr).2.1).1
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hd0
    have heOU : holderSemi1 γ (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => Real.log (Ω2 (u,v₀))) (Icc u₀ u₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    have heOV : holderSemi1 γ (Icc v₀ v₁) (iteratedDerivWithin 2 (fun v => Real.log (Ω2 (u₀,v))) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans le_self_add)
    have hedge := ctxHol_edge_holder_pairs hu hv 2 hωC hfin heOU heOV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have hh := ctxHol_linear_rectangle_holder_of_transverse_holder hell hv.le huLen hvLen hγ0 hγ1
      (f := partialU Q (partialU Q ω)) (A := fun _ => 0) (R := R)
      (K := 0) (L := 0) (M := k*Cp*T+ell*(W*N+M*D)*(1+S.toReal))
      (T := N*(1+S.toReal)) (B := (k*N+M)*(1+S.toReal)) (E := E.toReal)
      le_rfl le_rfl (by dsimp [T]; positivity) (by positivity) (by positivity) hE0
      hf continuousOn_const (Calc.contDiffOn_partialU hsol.2.1 (n := 0) hreg).continuousOn
      (by intros; simp) hRb hωUU (by intros; simp) hRl hedge.1
      (fun p hp => by simpa only [zero_mul,zero_add] using hd0 p hp)
    simp only [zero_mul,zero_add,Real.exp_zero,mul_one] at hh
    have haff := ctxHol_affine_two_sizes ha.le hb0 (show (0:ℝ) ≤ 0 from le_rfl) hS0 hE0
    have hreal : E.toReal+ell*(k*Cp*T+ell*(W*N+M*D)*(1+S.toReal))+((k*N+M)*(1+S.toReal))*ell ≤ C*T := by
      dsimp [a,b,C] at haff
      rw [abs_of_nonneg hk] at haff
      dsimp [C,a,b,T]
      simp only [abs_of_nonneg hk]
      convert haff using 1 <;> ring
    have hs := hh.trans (ENNReal.ofReal_le_ofReal hreal)
    rwa [he C hC.le] at hs

/-- Graph node CTX-HOL: the
pure second v log lapse derivative satisfies the actual level-two affine
source-edge Holder estimate, uniformly before the exponent and every field.
The transverse scalar coefficient is controlled with no top-order factor. -/
theorem ctxHol_omega_second_v_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let ω := fun p => Real.log (Ω2 p)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      holderSemi (α-1/2) Q (partialV Q (partialV Q ω)) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cp,hCp,hPhi⟩ := ctxHol_scalar_second_lower_exponent r₀ k hr₀ ell hell
  obtain ⟨M,D,hM,hD,hSource⟩ := ctxHol_omegaSecondSourceV_bounds r₀ k hr₀ ell hell
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀ ell hell
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let a := 1+ell*|k| *Cp
  let b := ell*|k| *Cp+ell^2*(W*N+M*D)+ell*(|k| *N+M)
  let C := a+b
  have ha : 0 < a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let E := edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ
  have hSfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  by_cases hfin : E=⊤
  · change _ ≤ ENNReal.ofReal C*(1+S+E)
    have hc : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    let γ := α-1/2
    let T := 1+S.toReal+E.toReal
    have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
    have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
    have hγα : γ ≤ α := by dsimp [γ]; linarith
    have hk : 0 ≤ k := by have hh := hb.1; linarith
    have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
    have hlo := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
    have ht := hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
    have hφUU : ∀ p ∈ Q, |partialV Q (partialV Q φ) p| ≤ N*(1+S.toReal) := by
      intro p hp; simpa [Q,List.ofFn_succ,Loc4b.pd] using ht.1 ![false,false] p hp
    have hωUU : ∀ p ∈ Q, |partialV Q (partialV Q ω) p| ≤ N*(1+S.toReal) := by
      intro p hp; simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using ht.2.1 ![false,false] p hp
    have hF : ∀ p ∈ Q, |phiForcing Q r φ p| ≤ W := by
      intro p hp
      have hh := hWb _ (ctxHol_scalarJets_mem_of_base hu hv hsol hb hp).1
      change ‖phiForcing Q r φ p‖ ≤ W at hh
      simpa only [Real.norm_eq_abs] using hh
    have hPUlip : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
        |partialU Q φ (u,v)-partialU Q φ (u,v')| ≤ W*|v-v'| := by
      intro v hv' v' hv'' u hu'
      have hm := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun v => partialU Q φ (u,v)) (f' := fun v => phiForcing Q r φ (u,v)) (C := W)
        (fun v hvmem => by
          have hh := Calc.hasDerivWithinAt_slice_partialV hu'
            ((Calc.contDiffOn_partialU hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero (u,v) ⟨hu',hvmem⟩)
          rw [Calc.partialV_partialU_comm hsol.2.1 (ctxHol_rectangle_closure_interior hu hv)
            hsol.2.2.2.2.1 ⟨hu',hvmem⟩,(ctxHol_mixed_equations hsol hr).1 ⟨hu',hvmem⟩] at hh
          exact hh)
        (fun v hv => by simpa only [Real.norm_eq_abs] using hF (u,v) ⟨hu',hv⟩) hv'' hv'
      simpa only [Real.norm_eq_abs] using hm
    have he (A : ℝ) (hA : 0 ≤ A) : ENNReal.ofReal (A*T)=ENNReal.ofReal A*(1+S+E) := by
      rw [ENNReal.ofReal_mul hA]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    have hp := (hPhi Λ α γ u₀ u₁ v₀ v₁ hu hv huLen hvLen hγ0 hγα hα1.le Ω2 r φ hsol hb).2
    change holderSemi γ Q (partialV Q (partialV Q φ)) ≤ ENNReal.ofReal Cp*(1+S+E) at hp
    rw [← he Cp hCp.le] at hp
    have hpp := ctxHol_pair_of_holder_bound (by dsimp [T]; positivity : 0 ≤ Cp*T) hp
    have hsrc := hSource Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
    let R := partialV Q (omegaForcing Λ Q Ω2 φ)
    have hReq (p : ℝ × ℝ) (hp : p ∈ Q) :
        R p=(-partialU Q φ p)*partialV Q (partialV Q φ) p+omegaSecondSourceV Λ Q Ω2 r φ p := by
      change partialV Q (omegaForcing Λ Q Ω2 φ) p = _
      rw [ctxHol_omegaForcing_partialV hsol hr (ctxHol_rectangle_closure_interior hu hv) hp]
      dsimp [omegaSecondSourceV]
      ring
    have hRb : ∀ p ∈ Q, |R p| ≤ (k*N+M)*(1+S.toReal) := by
      intro p hp
      rw [hReq p hp]
      have hxp := hφUU p hp
      have hbp := hsrc.1 p hp
      calc _ ≤ |partialU Q φ p| * |partialV Q (partialV Q φ) p|+|omegaSecondSourceV Λ Q Ω2 r φ p| := by
             simpa only [abs_mul,abs_neg] using abs_add_le ((-partialU Q φ p)*partialV Q (partialV Q φ) p) (omegaSecondSourceV Λ Q Ω2 r φ p)
           _ ≤ k*(N*(1+S.toReal))+M := by gcongr; exact (hlo p hp).2.2.1.1
           _ ≤ _ := by nlinarith [mul_nonneg hM hS0]
    have hRl : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
        |R (u,v)-R (u,v')| ≤ (k*Cp*T+ell*(W*N+M*D)*(1+S.toReal))* |v-v'| ^γ := by
      intro v hv' v' hv'' u hu'
      have hw : |v-v'| ≤ ell := abs_le.mpr ⟨by linarith [hv'.1,hv'.2,hv''.1,hv''.2],by linarith [hv'.1,hv'.2,hv''.1,hv''.2]⟩
      have hAd : |(-partialU Q φ (u,v))-(-partialU Q φ (u,v'))| ≤ (W*ell)* |v-v'| ^γ := by
        have heq : (-partialU Q φ (u,v))-(-partialU Q φ (u,v'))=-(partialU Q φ (u,v)-partialU Q φ (u,v')) := by ring
        rw [heq,abs_neg]
        exact (hPUlip v hv' v' hv'' u hu').trans (ctxHol_lipschitz_to_holder hell hγ0 hγ1 hW hw)
      have hBd := (hsrc.2 v hv' v' hv'' u hu').trans
        (ctxHol_lipschitz_to_holder hell hγ0 hγ1 (by positivity : 0 ≤ M*D*(1+S.toReal)) hw)
      have hh := ctxHol_affine_difference (f := partialV Q (partialV Q φ) (u,v))
        (by simpa only [abs_neg] using (hlo (u,v) ⟨hu',hv'⟩).2.2.1.1)
        (hφUU (u,v') ⟨hu',hv''⟩) hAd hBd
      rw [← hReq (u,v) ⟨hu',hv'⟩,← hReq (u,v') ⟨hu',hv''⟩] at hh
      have hx : |partialV Q (partialV Q φ) (u,v)-partialV Q (partialV Q φ) (u,v')| ≤ Cp*T* |v-v'| ^γ := by
        simpa [zDist,Real.sqrt_sq_eq_abs] using hpp (u,v) ⟨hu',hv'⟩ (u,v') ⟨hu',hv''⟩
      calc _ ≤ k* |partialV Q (partialV Q φ) (u,v)-partialV Q (partialV Q φ) (u,v')|+
          ((W*ell)*(N*(1+S.toReal))+(M*D*(1+S.toReal))*ell)* |v-v'| ^γ := hh
           _ ≤ k*(Cp*T* |v-v'| ^γ)+((W*ell)*(N*(1+S.toReal))+(M*D*(1+S.toReal))*ell)* |v-v'| ^γ := by gcongr
           _ = _ := by ring
    have hωC := (ctxHol_forcing_regular hsol hr).1
    have hreg := (ctxHol_forcing_regular hsol hr).2.2.1
    have hf : ContinuousOn (partialV Q (partialV Q ω)) Q :=
      (Calc.contDiffOn_iterate_partialV hsol.2.1 2 0 (by simpa [Q,ω] using hωC)).continuousOn
    have hd0 := (ctxHol_wave_top_transverse hu hv 1 hsol.2.1 hωC hωC hreg (ctxHol_mixed_equations hsol hr).2.1).2
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hd0
    have heOU : holderSemi1 γ (Icc u₀ u₁) (iteratedDerivWithin 2 (fun u => Real.log (Ω2 (u,v₀))) (Icc u₀ u₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))
    have heOV : holderSemi1 γ (Icc v₀ v₁) (iteratedDerivWithin 2 (fun v => Real.log (Ω2 (u₀,v))) (Icc v₀ v₁)) ≤ E :=
      le_add_self.trans (le_self_add.trans le_self_add)
    have hedge := ctxHol_edge_holder_pairs hu hv 2 hωC hfin heOU heOV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have hh := ctxHol_linear_rectangle_holder_v hell hu.le huLen hvLen hγ0 hγ1
      (f := partialV Q (partialV Q ω)) (A := fun _ => 0) (R := R)
      (K := 0) (L := 0) (M := k*Cp*T+ell*(W*N+M*D)*(1+S.toReal))
      (T := N*(1+S.toReal)) (B := (k*N+M)*(1+S.toReal)) (E := E.toReal)
      le_rfl le_rfl (by dsimp [T]; positivity) (by positivity) (by positivity) hE0
      hf continuousOn_const (Calc.contDiffOn_partialV hsol.2.1 (n := 0) hreg).continuousOn
      (by intros; simp) hRb hωUU (by intros; simp) hRl hedge.2
      (fun p hp => by simpa only [zero_mul,zero_add] using hd0 p hp)
    simp only [zero_mul,zero_add,Real.exp_zero,mul_one] at hh
    have haff := ctxHol_affine_two_sizes ha.le hb0 (show (0:ℝ) ≤ 0 from le_rfl) hS0 hE0
    have hreal : E.toReal+ell*(k*Cp*T+ell*(W*N+M*D)*(1+S.toReal))+((k*N+M)*(1+S.toReal))*ell ≤ C*T := by
      dsimp [a,b,C] at haff
      rw [abs_of_nonneg hk] at haff
      dsimp [C,a,b,T]
      simp only [abs_of_nonneg hk]
      convert haff using 1 <;> ring
    have hs := hh.trans (ENNReal.ofReal_le_ofReal hreal)
    rwa [he C hC.le] at hs

/-- Graph node CTX-HOL: the
pure third u radius derivative satisfies the actual level-two affine
source-edge Holder estimate, uniformly before the exponent and every field.
The transverse scalar coefficient is controlled with no top-order factor. -/
theorem ctxHol_radius_third_u_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let _ω := fun p => Real.log (Ω2 p)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      holderSemi (α-1/2) Q (partialU Q (partialU Q (partialU Q r))) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cp,hCp,hPhi⟩ := ctxHol_omega_second_u_holder r₀ k hr₀ ell hell
  obtain ⟨M,D,hM,hD,hSource⟩ := ctxHol_radiusSecondSourceU_bounds r₀ k hr₀ ell hell
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀ ell hell
  let K := |k|
  let W := K^2*(K^2+K)
  have hW : 0 ≤ W := by dsimp [W,K]; positivity
  let a := 1+ell*(|k|)^3*Cp
  let b := ell*(|k|)^3*Cp+ell^2*(W*N+M*D)+ell*((|k|)^3*N+M)
  let C := a+b
  have ha : 0 < a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let E := edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ
  have hSfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  by_cases hfin : E=⊤
  · change _ ≤ ENNReal.ofReal C*(1+S+E)
    have hc : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    let γ := α-1/2
    let T := 1+S.toReal+E.toReal
    have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
    have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
    have hγα : γ ≤ α := by dsimp [γ]; linarith
    have hk : 0 ≤ k := by have hh := hb.1; linarith
    have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
    have hlo := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
    have ht := hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
    have hφUU : ∀ p ∈ Q, |partialU Q (partialU Q ω) p| ≤ N*(1+S.toReal) := by
      intro p hp; simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using ht.2.1 ![true,true] p hp
    have hωUU : ∀ p ∈ Q, |partialU Q (partialU Q (partialU Q r)) p| ≤ N*(1+S.toReal) := by
      intro p hp; simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using ht.2.2 ![true,true,true] p hp
    let A := radiusForcing Λ Ω2 r
    have hAb : ∀ p ∈ Q, |A p| ≤ k^3 := by
      intro p hp
      have hΛ : |Λ/2| ≤ k := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hb.2.1]
      have hΩ := (hlo p hp).1
      have hrv := (hlo p hp).2.1
      change |Λ/2*Ω2 p*r p| ≤ _
      rw [abs_mul,abs_mul]
      calc _ ≤ k*k*k := by gcongr
           _ = _ := by ring
    have hAlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
        |A (u,v)-A (u',v)| ≤ W*|u-u'| := by
      intro u hu' u' hu'' v hv'
      have hm := (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u => A (u,v)) (f' := fun u => partialU Q A (u,v)) (C := W)
        (fun u hmem => Calc.hasDerivWithinAt_slice_partialU hv'
          (((ctxHol_forcing_regular hsol hr).2.2.2).differentiableOn (by norm_num) (u,v) ⟨hmem,hv'⟩))
        (fun u hmem => by
          have hh := (ctxHol_radiusForcing_first_bound hu hv hsol hb (p := (u,v)) ⟨hmem,hv'⟩).1
          simpa only [Real.norm_eq_abs,W,K,abs_of_nonneg hk] using hh) hu'' hu'
      simpa only [Real.norm_eq_abs] using hm
    have he (A : ℝ) (hA : 0 ≤ A) : ENNReal.ofReal (A*T)=ENNReal.ofReal A*(1+S+E) := by
      rw [ENNReal.ofReal_mul hA]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    have hp := hPhi Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
    change holderSemi γ Q (partialU Q (partialU Q ω)) ≤ ENNReal.ofReal Cp*(1+S+E) at hp
    rw [← he Cp hCp.le] at hp
    have hpp := ctxHol_pair_of_holder_bound (by dsimp [T]; positivity : 0 ≤ Cp*T) hp
    have hsrc := hSource Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
    let R := partialU Q (partialU Q (radiusForcing Λ Ω2 r))
    have hReq (p : ℝ × ℝ) (hp : p ∈ Q) :
        R p=A p*partialU Q (partialU Q ω) p+radiusSecondSourceU Λ Q Ω2 r p := by
      change partialU Q (partialU Q (radiusForcing Λ Ω2 r)) p = _
      rw [ctxHol_radiusForcing_partialU_partialU hsol hp]
      dsimp [A,radiusForcing,radiusSecondSourceU]
      ring
    have hRb : ∀ p ∈ Q, |R p| ≤ (k^3*N+M)*(1+S.toReal) := by
      intro p hp
      rw [hReq p hp]
      have hxp := hφUU p hp
      have hbp := hsrc.1 p hp
      calc _ ≤ |A p| * |partialU Q (partialU Q ω) p|+|radiusSecondSourceU Λ Q Ω2 r p| := by
             simpa only [abs_mul] using abs_add_le (A p*partialU Q (partialU Q ω) p) (radiusSecondSourceU Λ Q Ω2 r p)
           _ ≤ k^3*(N*(1+S.toReal))+M := by gcongr; exact hAb p hp
           _ ≤ _ := by nlinarith [mul_nonneg hM hS0]
    have hRl : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
        |R (u,v)-R (u',v)| ≤ (k^3*Cp*T+ell*(W*N+M*D)*(1+S.toReal))* |u-u'| ^γ := by
      intro u hu' u' hu'' v hv'
      have hw : |u-u'| ≤ ell := abs_le.mpr ⟨by linarith [hu'.1,hu'.2,hu''.1,hu''.2],by linarith [hu'.1,hu'.2,hu''.1,hu''.2]⟩
      have hAd : |A (u,v)-A (u',v)| ≤ (W*ell)*|u-u'|^γ :=
        (hAlip u hu' u' hu'' v hv').trans (ctxHol_lipschitz_to_holder hell hγ0 hγ1 hW hw)
      have hBd := (hsrc.2 u hu' u' hu'' v hv').trans
        (ctxHol_lipschitz_to_holder hell hγ0 hγ1 (by positivity : 0 ≤ M*D*(1+S.toReal)) hw)
      have hh := ctxHol_affine_difference (f := partialU Q (partialU Q ω) (u,v))
        (hAb (u,v) ⟨hu',hv'⟩)
        (hφUU (u',v) ⟨hu'',hv'⟩) hAd hBd
      rw [← hReq (u,v) ⟨hu',hv'⟩,← hReq (u',v) ⟨hu'',hv'⟩] at hh
      have hx : |partialU Q (partialU Q ω) (u,v)-partialU Q (partialU Q ω) (u',v)| ≤ Cp*T* |u-u'| ^γ := by
        simpa [zDist,Real.sqrt_sq_eq_abs] using hpp (u,v) ⟨hu',hv'⟩ (u',v) ⟨hu'',hv'⟩
      calc _ ≤ k^3* |partialU Q (partialU Q ω) (u,v)-partialU Q (partialU Q ω) (u',v)|+
          ((W*ell)*(N*(1+S.toReal))+(M*D*(1+S.toReal))*ell)* |u-u'| ^γ := hh
           _ ≤ k^3*(Cp*T* |u-u'| ^γ)+((W*ell)*(N*(1+S.toReal))+(M*D*(1+S.toReal))*ell)* |u-u'| ^γ := by gcongr
           _ = _ := by ring
    have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
    have hreg := (ctxHol_forcing_regular hsol hr).2.2.2
    have hf : ContinuousOn (partialU Q (partialU Q (partialU Q r))) Q :=
      (GGGou2.contDiffOn_iterate_partialU hsol.2.1 3 0 (by simpa [Q] using hsol.2.2.2.1)).continuousOn
    have hd0 := (ctxHol_wave_top_transverse hu hv 2 hsol.2.1 hsol.2.2.2.1 hr2 hreg (ctxHol_mixed_equations hsol hr).2.2).1
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hd0
    have heOU : holderSemi1 γ (Icc u₀ u₁) (iteratedDerivWithin 3 (fun u => r (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_add_self.trans le_self_add
    have heOV : holderSemi1 γ (Icc v₀ v₁) (iteratedDerivWithin 3 (fun v => r (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self
    have hedge := ctxHol_edge_holder_pairs hu hv 3 hsol.2.2.2.1 hfin heOU heOV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have hh := ctxHol_linear_rectangle_holder_of_transverse_holder hell hv.le huLen hvLen hγ0 hγ1
      (f := partialU Q (partialU Q (partialU Q r))) (A := fun _ => 0) (R := R)
      (K := 0) (L := 0) (M := k^3*Cp*T+ell*(W*N+M*D)*(1+S.toReal))
      (T := N*(1+S.toReal)) (B := (k^3*N+M)*(1+S.toReal)) (E := E.toReal)
      le_rfl le_rfl (by dsimp [T]; positivity) (by positivity) (by positivity) hE0
      hf continuousOn_const (GGGou2.contDiffOn_iterate_partialU hsol.2.1 2 0 (by simpa [Q] using hreg)).continuousOn
      (by intros; simp) hRb hωUU (by intros; simp) hRl hedge.1
      (fun p hp => by simpa only [zero_mul,zero_add] using hd0 p hp)
    simp only [zero_mul,zero_add,Real.exp_zero,mul_one] at hh
    have haff := ctxHol_affine_two_sizes ha.le hb0 (show (0:ℝ) ≤ 0 from le_rfl) hS0 hE0
    have hreal : E.toReal+ell*(k^3*Cp*T+ell*(W*N+M*D)*(1+S.toReal))+((k^3*N+M)*(1+S.toReal))*ell ≤ C*T := by
      dsimp [a,b,C] at haff
      rw [abs_of_nonneg hk] at haff
      dsimp [C,a,b,T,K]
      simp only [abs_of_nonneg hk]
      convert haff using 1 <;> ring
    have hs := hh.trans (ENNReal.ofReal_le_ofReal hreal)
    rwa [he C hC.le] at hs

/-- Graph node CTX-HOL: the
pure third v radius derivative satisfies the actual level-two affine
source-edge Holder estimate, uniformly before the exponent and every field.
The transverse scalar coefficient is controlled with no top-order factor. -/
theorem ctxHol_radius_third_v_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 1 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    1/2 < α → α < 1 → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let _ω := fun p => Real.log (Ω2 p)
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      holderSemi (α-1/2) Q (partialV Q (partialV Q (partialV Q r))) ≤ ENNReal.ofReal C*
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ+edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cp,hCp,hPhi⟩ := ctxHol_omega_second_v_holder r₀ k hr₀ ell hell
  obtain ⟨M,D,hM,hD,hSource⟩ := ctxHol_radiusSecondSourceV_bounds r₀ k hr₀ ell hell
  obtain ⟨N,hN,hTop⟩ := ctxHol_levelTwo_null_word_bounds r₀ k hr₀ ell hell
  let K := |k|
  let W := K^2*(K^2+K)
  have hW : 0 ≤ W := by dsimp [W,K]; positivity
  let a := 1+ell*(|k|)^3*Cp
  let b := ell*(|k|)^3*Cp+ell^2*(W*N+M*D)+ell*((|k|)^3*N+M)
  let C := a+b
  have ha : 0 < a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let ω := fun p => Real.log (Ω2 p)
  let S := edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ
  let E := edgeTwo α u₀ u₁ v₀ v₁ Ω2 r φ
  have hSfin : S ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have hS0 : 0 ≤ S.toReal := ENNReal.toReal_nonneg
  by_cases hfin : E=⊤
  · change _ ≤ ENNReal.ofReal C*(1+S+E)
    have hc : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
    simp only [hfin,add_top,ENNReal.mul_top hc,le_top]
  · have hE0 : 0 ≤ E.toReal := ENNReal.toReal_nonneg
    let γ := α-1/2
    let T := 1+S.toReal+E.toReal
    have hγ0 : 0 ≤ γ := by dsimp [γ]; linarith
    have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
    have hγα : γ ≤ α := by dsimp [γ]; linarith
    have hk : 0 ≤ k := by have hh := hb.1; linarith
    have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
    have hlo := fun p hp => ctxHol_base_null_bounds hu hv hsol hb (p := p) hp
    have ht := hTop Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
    have hφUU : ∀ p ∈ Q, |partialV Q (partialV Q ω) p| ≤ N*(1+S.toReal) := by
      intro p hp; simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using ht.2.1 ![false,false] p hp
    have hωUU : ∀ p ∈ Q, |partialV Q (partialV Q (partialV Q r)) p| ≤ N*(1+S.toReal) := by
      intro p hp; simpa [Q,ω,List.ofFn_succ,Loc4b.pd] using ht.2.2 ![false,false,false] p hp
    let A := radiusForcing Λ Ω2 r
    have hAb : ∀ p ∈ Q, |A p| ≤ k^3 := by
      intro p hp
      have hΛ : |Λ/2| ≤ k := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [hb.2.1]
      have hΩ := (hlo p hp).1
      have hrv := (hlo p hp).2.1
      change |Λ/2*Ω2 p*r p| ≤ _
      rw [abs_mul,abs_mul]
      calc _ ≤ k*k*k := by gcongr
           _ = _ := by ring
    have hAlip : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
        |A (u,v)-A (u,v')| ≤ W*|v-v'| := by
      intro v hv' v' hv'' u hu'
      have hm := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun v => A (u,v)) (f' := fun v => partialV Q A (u,v)) (C := W)
        (fun v hmem => Calc.hasDerivWithinAt_slice_partialV hu'
          (((ctxHol_forcing_regular hsol hr).2.2.2).differentiableOn (by norm_num) (u,v) ⟨hu',hmem⟩))
        (fun v hmem => by
          have hh := (ctxHol_radiusForcing_first_bound hu hv hsol hb (p := (u,v)) ⟨hu',hmem⟩).2
          simpa only [Real.norm_eq_abs,W,K,abs_of_nonneg hk] using hh) hv'' hv'
      simpa only [Real.norm_eq_abs] using hm
    have he (A : ℝ) (hA : 0 ≤ A) : ENNReal.ofReal (A*T)=ENNReal.ofReal A*(1+S+E) := by
      rw [ENNReal.ofReal_mul hA]
      congr 1
      dsimp [T]
      rw [ENNReal.ofReal_add (by positivity) hE0,ENNReal.ofReal_add (by norm_num) hS0,
        ENNReal.ofReal_one,ENNReal.ofReal_toReal hSfin,ENNReal.ofReal_toReal hfin]
    have hp := hPhi Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ hsol hb
    change holderSemi γ Q (partialV Q (partialV Q ω)) ≤ ENNReal.ofReal Cp*(1+S+E) at hp
    rw [← he Cp hCp.le] at hp
    have hpp := ctxHol_pair_of_holder_bound (by dsimp [T]; positivity : 0 ≤ Cp*T) hp
    have hsrc := hSource Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ hsol hb
    let R := partialV Q (partialV Q (radiusForcing Λ Ω2 r))
    have hReq (p : ℝ × ℝ) (hp : p ∈ Q) :
        R p=A p*partialV Q (partialV Q ω) p+radiusSecondSourceV Λ Q Ω2 r p := by
      change partialV Q (partialV Q (radiusForcing Λ Ω2 r)) p = _
      rw [ctxHol_radiusForcing_partialV_partialV hsol hp]
      dsimp [A,radiusForcing,radiusSecondSourceV]
      ring
    have hRb : ∀ p ∈ Q, |R p| ≤ (k^3*N+M)*(1+S.toReal) := by
      intro p hp
      rw [hReq p hp]
      have hxp := hφUU p hp
      have hbp := hsrc.1 p hp
      calc _ ≤ |A p| * |partialV Q (partialV Q ω) p|+|radiusSecondSourceV Λ Q Ω2 r p| := by
             simpa only [abs_mul] using abs_add_le (A p*partialV Q (partialV Q ω) p) (radiusSecondSourceV Λ Q Ω2 r p)
           _ ≤ k^3*(N*(1+S.toReal))+M := by gcongr; exact hAb p hp
           _ ≤ _ := by nlinarith [mul_nonneg hM hS0]
    have hRl : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
        |R (u,v)-R (u,v')| ≤ (k^3*Cp*T+ell*(W*N+M*D)*(1+S.toReal))* |v-v'| ^γ := by
      intro v hv' v' hv'' u hu'
      have hw : |v-v'| ≤ ell := abs_le.mpr ⟨by linarith [hv'.1,hv'.2,hv''.1,hv''.2],by linarith [hv'.1,hv'.2,hv''.1,hv''.2]⟩
      have hAd : |A (u,v)-A (u,v')| ≤ (W*ell)*|v-v'|^γ :=
        (hAlip v hv' v' hv'' u hu').trans (ctxHol_lipschitz_to_holder hell hγ0 hγ1 hW hw)
      have hBd := (hsrc.2 v hv' v' hv'' u hu').trans
        (ctxHol_lipschitz_to_holder hell hγ0 hγ1 (by positivity : 0 ≤ M*D*(1+S.toReal)) hw)
      have hh := ctxHol_affine_difference (f := partialV Q (partialV Q ω) (u,v))
        (hAb (u,v) ⟨hu',hv'⟩)
        (hφUU (u,v') ⟨hu',hv''⟩) hAd hBd
      rw [← hReq (u,v) ⟨hu',hv'⟩,← hReq (u,v') ⟨hu',hv''⟩] at hh
      have hx : |partialV Q (partialV Q ω) (u,v)-partialV Q (partialV Q ω) (u,v')| ≤ Cp*T* |v-v'| ^γ := by
        simpa [zDist,Real.sqrt_sq_eq_abs] using hpp (u,v) ⟨hu',hv'⟩ (u,v') ⟨hu',hv''⟩
      calc _ ≤ k^3* |partialV Q (partialV Q ω) (u,v)-partialV Q (partialV Q ω) (u,v')|+
          ((W*ell)*(N*(1+S.toReal))+(M*D*(1+S.toReal))*ell)* |v-v'| ^γ := hh
           _ ≤ k^3*(Cp*T* |v-v'| ^γ)+((W*ell)*(N*(1+S.toReal))+(M*D*(1+S.toReal))*ell)* |v-v'| ^γ := by gcongr
           _ = _ := by ring
    have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
    have hreg := (ctxHol_forcing_regular hsol hr).2.2.2
    have hf : ContinuousOn (partialV Q (partialV Q (partialV Q r))) Q :=
      (Calc.contDiffOn_iterate_partialV hsol.2.1 3 0 (by simpa [Q] using hsol.2.2.2.1)).continuousOn
    have hd0 := (ctxHol_wave_top_transverse hu hv 2 hsol.2.1 hsol.2.2.2.1 hr2 hreg (ctxHol_mixed_equations hsol hr).2.2).2
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hd0
    have heOU : holderSemi1 γ (Icc u₀ u₁) (iteratedDerivWithin 3 (fun u => r (u,v₀)) (Icc u₀ u₁)) ≤ E :=
      le_add_self.trans le_self_add
    have heOV : holderSemi1 γ (Icc v₀ v₁) (iteratedDerivWithin 3 (fun v => r (u₀,v)) (Icc v₀ v₁)) ≤ E :=
      le_add_self
    have hedge := ctxHol_edge_holder_pairs hu hv 3 hsol.2.2.2.1 hfin heOU heOV
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at hedge
    have hh := ctxHol_linear_rectangle_holder_v hell hu.le huLen hvLen hγ0 hγ1
      (f := partialV Q (partialV Q (partialV Q r))) (A := fun _ => 0) (R := R)
      (K := 0) (L := 0) (M := k^3*Cp*T+ell*(W*N+M*D)*(1+S.toReal))
      (T := N*(1+S.toReal)) (B := (k^3*N+M)*(1+S.toReal)) (E := E.toReal)
      le_rfl le_rfl (by dsimp [T]; positivity) (by positivity) (by positivity) hE0
      hf continuousOn_const (Calc.contDiffOn_iterate_partialV hsol.2.1 2 0 (by simpa [Q] using hreg)).continuousOn
      (by intros; simp) hRb hωUU (by intros; simp) hRl hedge.2
      (fun p hp => by simpa only [zero_mul,zero_add] using hd0 p hp)
    simp only [zero_mul,zero_add,Real.exp_zero,mul_one] at hh
    have haff := ctxHol_affine_two_sizes ha.le hb0 (show (0:ℝ) ≤ 0 from le_rfl) hS0 hE0
    have hreal : E.toReal+ell*(k^3*Cp*T+ell*(W*N+M*D)*(1+S.toReal))+((k^3*N+M)*(1+S.toReal))*ell ≤ C*T := by
      dsimp [a,b,C] at haff
      rw [abs_of_nonneg hk] at haff
      dsimp [C,a,b,T,K]
      simp only [abs_of_nonneg hk]
      convert haff using 1 <;> ring
    have hs := hh.trans (ENNReal.ofReal_le_ofReal hreal)
    rwa [he C hC.le] at hs

end CriticalCollapse.CtxHol.Long
