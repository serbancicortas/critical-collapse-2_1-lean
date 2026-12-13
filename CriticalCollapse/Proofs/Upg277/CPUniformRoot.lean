module

public import CriticalCollapse.Proofs.Upg277.CPUniformIteration
public import CriticalCollapse.Proofs.C3xK.CompactBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass Rho260 Cxt273 BdBondi CextO2 CextO3
open scoped ENNReal BigOperators

/-- Graph node C3-UPG, consumed clauses (i), (ii), (iv)
(580–622): coefficient functions are chosen from
Lambda and alpha before R, a, the datum and the development. Their only
remaining argument is the low persistence cap CP. The source closed
triangle is classical C3 and has finite tracked norms with the explicit
ceil(4a/(3l0)) affine-iteration bound. Clause (iii) is unconsumed. -/
theorem c3Upg (Λ α : ℝ) (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) :
    ∃ A B b0 b1 : ℝ → ℝ,
    (∀ CP : ℝ, 1 ≤ CP → 1 ≤ A CP ∧ 0 ≤ B CP ∧ 0 ≤ b0 CP ∧ 0 ≤ b1 CP) ∧
    ∀ (R a : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
    0 < a → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ → MemY3 α R d →
    centreTriangle 0 a ⊆ D → (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
    ContDiffOn ℝ 3 Ω (centreTriangle 0 a) ∧
    ContDiffOn ℝ 4 r (centreTriangle 0 a) ∧
    ContDiffOn ℝ 3 φ (centreTriangle 0 a) ∧
    _root_.CriticalCollapse.Inv.MemX3Alpha α 0 a (pullbackRhoT φ) ∧
    c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r) < ⊤ ∧
    c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 a))
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ ∧
    ∃ CP : ℝ, 1 ≤ CP ∧ yNorm α R d ≤ CP ∧ a ≤ 2*CP ∧
      let l0 := rhoC3V0 Λ α CP
      let N := Nat.ceil (4*a/(3*l0))
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 a))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤
      ENNReal.ofReal (((A CP)+1)^N*((b0 CP)+((b1 CP)+1)*y3Norm α R d)+
        (B CP)*∑ k ∈ Finset.range N, ((A CP)+1)^k) := by
  classical
  choose A B b0 b1 hA hB hb0 hb1 hbound using
    (fun CP : ℝ => c3Upg_CP_explicit_bound_of_persistence Λ α (max 1 CP) hΛ hα (le_max_left _ _))
  refine ⟨A,B,b0,b1,(fun CP _ => ⟨hA CP,hB CP,hb0 CP,hb1 CP⟩),?_⟩
  intro R a d D Ω r φ ha haR hdev hd hD hv
  have hreg := c3Upg_regular_and_X3 hΛ hα ha haR hdev hd hD hv
  obtain ⟨K,hK⟩ := C3xK.c3xK_compactBounds hdev hΛ hD hv
  have hb : LowerBounds K (lowerRegion a D) D Ω r φ := by
    have hh (p : ℝ × ℝ) (hp : p ∈ lowerRegion a D) :=
      hK.2 p (show p ∈ centreTriangle 0 a from ⟨hp.1,hp.2.1,hp.2.2.1⟩)
    exact ⟨fun p hp => (hh p hp).1,
      fun p hp => (hh p hp).2.1.1,fun p hp => (hh p hp).2.1.2,
      fun p hp => (hh p hp).2.2.1.1,fun p hp => (hh p hp).2.2.1.2,
      fun p hp => (hh p hp).2.2.2.1,fun p hp => (hh p hp).2.2.2.2⟩
  let M := yNorm α R d
  obtain ⟨CP0,hCP0,hpers⟩ := Pers270.ctxPersCt_uniform K M a R (|Λ|) α ha hα
  let CP := max CP0 (max 1 (max K (max M R)))
  have hCP0CP : CP0 ≤ CP := le_max_left _ _
  have hlowCP : max 1 (max K (max M R)) ≤ CP := le_max_right _ _
  have hCP1 : 1 ≤ CP := (le_max_left _ _).trans hlowCP
  have hKCP : K ≤ CP := (le_max_left _ _).trans ((le_max_right _ _).trans hlowCP)
  have hMCP : M ≤ CP := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlowCP))
  have hRCP : R ≤ CP := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlowCP))
  have haCP : a ≤ 2*CP := haR.trans (by linarith only [hRCP])
  have hInv : CP⁻¹ ≤ K⁻¹ := (inv_le_inv₀ (zero_lt_one.trans_le hCP1) (zero_lt_one.trans_le hK.1)).mpr hKCP
  have hbCP : LowerBounds CP (lowerRegion a D) D Ω r φ :=
    ⟨fun p hp => (hb.scalar p hp).trans hKCP,
      fun p hp => hInv.trans (hb.lapseLower p hp),fun p hp => (hb.lapseUpper p hp).trans hKCP,
      fun p hp => hInv.trans (hb.radiusVLower p hp),fun p hp => (hb.radiusVUpper p hp).trans hKCP,
      fun p hp => hInv.trans (hb.radiusULower p hp),fun p hp => (hb.radiusUUpper p hp).trans hKCP⟩
  have hlow := hpers Λ d D Ω r φ hΛ rfl haR hdev (gtCtY1_c3_mem hd.1 α hα.2) le_rfl hD hb
  have hTop : ∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal CP :=
    fun t ht => ((hlow.1 t ht).2).trans (ENNReal.ofReal_le_ofReal hCP0CP)
  have hArea : ∀ u ∈ Ico 0 a, ∃ F : ℝ → ℝ, MemY α (r (u,a)) F ∧
      yNorm α (r (u,a)) F ≤ CP ∧ ∀ v ∈ Icc u a, φ (u,v)=F (r (u,v)) := by
    intro u hu
    obtain ⟨_,_,F,hF,hFN,hrep⟩ := hlow.2.1 u hu
    exact ⟨F,hF,hFN.trans hCP0CP,hrep⟩
  have hboundCP := hbound CP
  rw [max_eq_right hCP1] at hboundCP
  have hout := hboundCP a R ha haCP hdev.1 d D Ω r φ haR hdev hd hMCP hD hv hbCP hTop hArea
  exact ⟨hreg.1,hreg.2.1,hreg.2.2.1,hreg.2.2.2.1,hreg.2.2.2.2.1,hreg.2.2.2.2.2,
    CP,hCP1,hMCP,haCP,hout⟩

end CriticalCollapse.Upg277
