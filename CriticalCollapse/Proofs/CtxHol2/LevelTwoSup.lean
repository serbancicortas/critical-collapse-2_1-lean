module

public import CriticalCollapse.Proofs.CtxHol2.GeometrySup
public import CriticalCollapse.Proofs.CtxHol2.WaveWords

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set CentreExt ZClass

/-- Graph node CTX-HOL: the complete level-two
sup estimate for the source T_Q in (rho,t) coordinates. One constant depending
only on r0,k is chosen before Lambda, every rectangle, every solution and all
edge data. No top-order or transport hypothesis is added to the node. -/
theorem ctxHol_levelTwoSup (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      interiorTwoSup Q Ω2 r φ ≤ ENNReal.ofReal C *
        (1+edgeTwoSup u₀ u₁ v₀ v₁ Ω2 r φ) := by
  obtain ⟨Cφ,hCφ,hφ⟩ := ctxHol_scalar_second_pure_sup r₀ k hr₀
  obtain ⟨Cω,hCω,hω⟩ := ctxHol_omega_second_pure_sup r₀ k hr₀
  obtain ⟨Cr,hCr,hr⟩ := ctxHol_radius_third_pure_sup r₀ k hr₀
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
  refine ⟨16*B,by positivity,?_⟩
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
  have htop := ctxHol_interiorTwoSup_of_null_words hsol.2.1 hsol.2.2.2.2.1 hωC hsol.2.2.2.1
    (by positivity : 0 ≤ B*(1+S)) hwordφ hwordω hwordr
  have hfin : E ≠ ⊤ := (ctxHol_edgeTwoSup_finite hu hv hsol).ne
  have he : ENNReal.ofReal (16*(B*(1+S))) = ENNReal.ofReal (16*B)*(1+E) := by
    rw [← mul_assoc,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by norm_num) hS,ENNReal.ofReal_one,ENNReal.ofReal_toReal hfin]
  rwa [he] at htop

/-- Graph node CTX-HOL: the complete null
word families satisfy the same uniform affine source-edge sup bound before
coordinate conversion. This exposes the quantitative inputs for Holder transport. -/
theorem ctxHol_levelTwo_null_word_bounds (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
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
  obtain ⟨Cφ,hCφ,hφ⟩ := ctxHol_scalar_second_pure_sup r₀ k hr₀
  obtain ⟨Cω,hCω,hω⟩ := ctxHol_omega_second_pure_sup r₀ k hr₀
  obtain ⟨Cr,hCr,hr⟩ := ctxHol_radius_third_pure_sup r₀ k hr₀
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

end CriticalCollapse.CtxHol
