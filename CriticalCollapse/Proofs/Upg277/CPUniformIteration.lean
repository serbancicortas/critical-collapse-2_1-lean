module

public import CriticalCollapse.Proofs.Upg277.CPUniformStep
public import CriticalCollapse.Proofs.Upg277.BaseAffineBound
public import CriticalCollapse.Proofs.Upg277.AugmentedIteration

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass Rho260 Cxt273 BdBondi CextO2 CextO3
open scoped ENNReal BigOperators

/-- Graph node C3-UPG(iv), uniform low-cap iteration
: A, B and the base coefficients depend on CP,
alpha and Lambda alone, before the actual a. The persistence inputs
are the predecessor's top-two and area-radius datum conclusions. -/
theorem c3Upg_CP_explicit_bound_of_persistence (Λ α CP : ℝ)
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hCP1 : 1 ≤ CP) :
    ∃ A B b0 b1 : ℝ, 1 ≤ A ∧ 0 ≤ B ∧ 0 ≤ b0 ∧ 0 ≤ b1 ∧
    let l0 := rhoC3V0 Λ α CP
    ∀ (a R : ℝ), 0 < a → a ≤ 2*CP → 0 < R →
    let N := Nat.ceil (4*a/(3*l0))
    ∀ (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ → MemY3 α R d → yNorm α R d ≤ CP →
      centreTriangle 0 a ⊆ D → (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
      LowerBounds CP (lowerRegion a D) D Ω r φ →
      (∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal CP) →
      (∀ u ∈ Ico 0 a, ∃ F : ℝ → ℝ, MemY α (r (u,a)) F ∧
        yNorm α (r (u,a)) F ≤ CP ∧ ∀ v ∈ Icc u a, φ (u,v)=F (r (u,v))) →
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 a))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤
      ENNReal.ofReal ((A+1)^N*(b0+(b1+1)*y3Norm α R d)+B*∑ k ∈ Finset.range N, (A+1)^k) := by
  have hCP : 0 ≤ CP := zero_le_one.trans hCP1
  obtain ⟨G,A,hG,hA,hstep⟩ := c3Upg_step_CP_affine_of_persistence Λ α CP hΛ hα hCP1
  let M2 := CP
  let l0 := rhoC3V0 Λ α M2
  let eta := l0/4
  have hM2 : 0 ≤ M2 := hCP
  have hl0 : 0 < l0 := (rhoC3_constants_pos (Λ := Λ) hα hM2 (by norm_num : (0:ℝ)<1)).2.2.2.1
  obtain ⟨b0,b1,hb0,hb1,hbase⟩ := c3Upg_base_affine Λ α M2 hΛ hα hM2
  refine ⟨A,A,b0,b1,hA,zero_le_one.trans hA,hb0,hb1,?_⟩
  dsimp only
  intro a R ha haCP hR
  let N := Nat.ceil (4*a/(3*l0))
  intro d D Ω r φ haR hdev hd hNorm hD hv hb hTop hArea
  let Y := y3Norm α R d
  let T := fun t => c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT φ)+
    c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT r)+
    c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT (fun p => Real.log (Ω p)))
  have hY : 0 ≤ Y := y3Norm_nonneg
  have hbase0 := hbase R a d D Ω r φ hdev hd hNorm ha haR hD
  have hbreal : 0 ≤ b0+b1*Y := by positivity
  have hbaug : 0 ≤ b0+(b1+1)*Y := by positivity
  by_cases hal : a ≤ l0
  · rw [min_eq_left hal] at hbase0
    apply hbase0.trans (ENNReal.ofReal_le_ofReal ?_)
    have hA1 : 1 ≤ A+1 := by linarith only [hA]
    have hpow : 1 ≤ (A+1)^N := one_le_pow₀ hA1
    have hs : 0 ≤ A*∑ k ∈ Finset.range N, (A+1)^k := by positivity
    calc b0+b1*Y ≤ b0+(b1+1)*Y := by nlinarith only [hY]
         _ ≤ (A+1)^N*(b0+(b1+1)*Y) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow hbaug
         _ ≤ (A+1)^N*(b0+(b1+1)*Y)+A*∑ k ∈ Finset.range N, (A+1)^k := le_add_of_nonneg_right hs
  have hl0a : l0 ≤ a := (lt_of_not_ge hal).le
  rw [min_eq_right hl0a] at hbase0
  have hfinite : ∀ t : ℝ, l0 ≤ t → t < a → T t < ⊤ := by
    intro t ht hta
    have ht0 : 0 < t := hl0.trans_le ht
    have hs : centreTriangle 0 t ⊆ centreTriangle 0 a := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hta.le⟩
    have hh := c3Upg_classical_tracked hΛ hα ht0 (hta.le.trans haR) hdev hd
      (fun p hp => hD (hs hp)) (fun p hp => hv p (hs hp))
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hh.2.2.2.1,hh.2.2.2.2.1⟩,hh.2.2.2.2.2⟩
  have hactualStep : ∀ t : ℝ, l0 ≤ t → t < a →
      T (min a (t+3*l0/4)) ≤ ENNReal.ofReal (A*(1+Y+(T t).toReal)) := by
    intro t ht hta
    have ht0 : 0 < t := hl0.trans_le ht
    have hs : centreTriangle 0 t ⊆ centreTriangle 0 a := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hta.le⟩
    have hh := c3Upg_classical_tracked hΛ hα ht0 (hta.le.trans haR) hdev hd
      (fun p hp => hD (hs hp)) (fun p hp => hv p (hs hp))
    let P := (c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT φ)).toReal
    let W := (c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 t))
      (pullbackRhoT (fun p => Real.log (Ω p)))).toReal
    let Q := (c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT r)).toReal
    have hP : 0 ≤ P := ENNReal.toReal_nonneg
    have hW : 0 ≤ W := ENNReal.toReal_nonneg
    have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
    have hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT φ) ≤ ENNReal.ofReal P := by
      rw [ENNReal.ofReal_toReal hh.2.2.2.1.ne]
    have hw : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 t))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal W := by rw [ENNReal.ofReal_toReal hh.2.2.2.2.2.ne]
    have hq : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT r) ≤ ENNReal.ofReal Q := by
      rw [ENNReal.ofReal_toReal hh.2.2.2.2.1.ne]
    have hηt : eta ≤ t := by dsimp [eta]; linarith only [ht,hl0]
    have hnext := (hstep a R ha haCP hR d D Ω r φ haR hdev hd hNorm hD hv hb hTop hArea t hηt hta P W Q hP hW hQ hp hw hq).2
    have he : (T t).toReal=P+Q+W := by
      dsimp only [T,P,Q,W]
      rw [ENNReal.toReal_add (ENNReal.add_lt_top.mpr ⟨hh.2.2.2.1,hh.2.2.2.2.1⟩).ne hh.2.2.2.2.2.ne,
        ENNReal.toReal_add hh.2.2.2.1.ne hh.2.2.2.2.1.ne]
    apply hnext.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [he]
    dsimp only [Y]
    exact le_of_eq (by ring)
  have hout := c3Upg_augmentedIteration hl0 hl0a hA hY hbreal hbase0 hfinite hactualStep
  apply hout.trans (ENNReal.ofReal_le_ofReal ?_)
  exact le_of_eq (by ring)

end CriticalCollapse.Upg277
