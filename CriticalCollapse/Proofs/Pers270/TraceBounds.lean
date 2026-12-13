module

public import CriticalCollapse.Proofs.Pers259.NearDatum
public import CriticalCollapse.Proofs.CextO2.CentreTrace
public import CriticalCollapse.Proofs.Znorm186.JetNorm

@[expose] public section
namespace CriticalCollapse.Pers270
open Set CentreExt CextO CextO2 BdBondi DoubleNull ZClass
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-PERS, clause (ii), norm bookkeeping: canonical C2 bounds control the full ordered-coordinate C2 norm. -/
theorem fieldC2Norm_le {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hS : UniqueDiffOn ℝ S) (hacc : S ⊆ closure (interior S))
    (hf : ContDiffOn ℝ 2 f S) (hB : 0 ≤ B)
    (h0 : ∀ p ∈ S, |f p| ≤ B)
    (h1 : ∀ p ∈ S, |partialU S f p| ≤ B ∧ |partialV S f p| ≤ B)
    (h2 : ∀ p ∈ S, ∀ i : Fin 3, |secondPartials S f i p| ≤ B) :
    fieldCkNorm 2 S f ≤ B := by
  apply Znorm186.fieldCkNorm_le_of_jetDist hS hf hB
  rw [GtCt14.jetDist_zero_succ]
  refine ⟨h0,?_,?_⟩
  · rw [GtCt14.jetDist_zero_succ]
    refine ⟨fun p hp => (h1 p hp).1,?_,?_⟩
    · intro p hp
      simpa [sub_zero,secondPartials] using h2 p hp 0
    · intro p hp
      change |partialV S (partialU S f) p-0| ≤ B
      rw [sub_zero,← partialU_partialV_comm hf hS hp (hacc hp)]
      exact h2 p hp 1
  · rw [GtCt14.jetDist_zero_succ]
    refine ⟨fun p hp => (h1 p hp).2,?_,?_⟩
    · intro p hp
      simpa [sub_zero,secondPartials] using h2 p hp 1
    · intro p hp
      simpa [sub_zero,secondPartials] using h2 p hp 2

/-- Graph node CTX-PERS, clause (ii): a uniform
model top2 bound, the original datum and (K) give an explicit X norm bound on
any closed triangle contained in the lower region. No global smoothness is used. -/
theorem ctxPers_scalar_norm {Λ R a α K M b C : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hb0 : 0 < b) (hsub : centreTriangle 0 b ⊆ lowerRegion a D)
    (hC : 0 ≤ C) (hTop : truncatedTopTwo α b Ω r φ ≤ ENNReal.ofReal C) :
    MemXAlpha α b (pullbackRhoT φ) ∧
      xAlphaNorm α b (pullbackRhoT φ) ≤ M+a*K+K+2*C := by
  let Q := centreTriangle 0 b
  let S := rhoTDomain Q
  let f := pullbackRhoT φ
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hQ := uniqueDiffOn_centreTriangle hb0
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_rhoTDomain hQ
  have hacc : S ⊆ closure (interior S) := by
    have he := C3Gauge.loc4Gauge_deltaJ 0 b
    simp only [zero_add] at he
    rw [show S = rhoTDomain (centreTriangle 0 b) from rfl,he]
    exact Loc4b.subset_closure_interior_deltaJ 0 hb0
  have hφD := hdev.2.2.2.2.2.1.2.2.2.2.1
  have hφQ := hφD.mono hQD
  have hf : ContDiffOn ℝ 2 f S := contDiffOn_pullbackRhoT hφQ
  have hM : 0 ≤ M := YClass.yNorm_nonneg.trans hNorm
  have hB : 0 ≤ M+a*K+K+C := by positivity
  have hfirst : ∀ p ∈ S, |partialU S f p| ≤ K ∧ |partialV S f p| ≤ K := by
    intro p hp
    have hx := hsub hp
    have hdiff := hφQ.differentiableOn (by norm_num) _ hp
    have heU := partialU_pullbackRhoT (hS p hp) hdiff
    have heV := partialV_pullbackRhoT (hS p hp) hdiff
    have hpu := Model2.partialU_subset hQD hQ hp (hφD.differentiableOn (by norm_num) _ hx.2.2.2)
    have hpv := Model2.partialV_subset hQD hQ hp (hφD.differentiableOn (by norm_num) _ hx.2.2.2)
    rw [hpu,hpv] at heU heV
    constructor
    · rw [heU]
      exact (abs_sub _ _).trans (by simpa only [add_comm] using hb.scalar _ hx)
    · rw [heV]
      exact (abs_add_le _ _).trans (hb.scalar _ hx)
  have hck : fieldCkNorm 2 S f ≤ M+a*K+K+C :=
    fieldC2Norm_le hS hacc hf hB
      (fun p hp => (ctxPers_scalar_value_bound hdev hb hd hNorm (hsub hp)).trans (by nlinarith [mul_nonneg ha hK]))
      (fun p hp => ⟨(hfirst p hp).1.trans (by nlinarith [mul_nonneg ha hK]),(hfirst p hp).2.trans (by nlinarith [mul_nonneg ha hK])⟩)
      (fun p hp i => ((topTwo_point_abs_bounds hC hTop hp).1 i).trans (by nlinarith [mul_nonneg ha hK]))
  have hz := Cext206.topTwo_scalar_weightedSize_le hS hacc hf
    (ω := pullbackRhoT (fun p => Real.log (Ω p))) (r := pullbackRhoT r) (α := α)
  rw [Znorm186.weightedSize_eq_zTop] at hz
  have hs : BddAbove (fieldHolderSet 2 (α-1/2) S f) ∧
      BddAbove (fieldWeightedSet 2 α S f) ∧
      fieldCombinedSemi 2 (α-1/2) α S f ≤ C :=
    Znorm186.fieldSemis_le_zTop hS hf hC (hz.trans hTop)
  have hcpt : IsCompact S := by
    rw [show S = rhoTDomain (centreTriangle 0 b) from rfl,rhoTDomain_centreTriangle]
    exact isCompact_sidewaysTriangle 0 b
  have he : S = _root_.CriticalCollapse.Inv.triangle 0 b := by
    simpa only [zero_add,Mt2Fix201.triangle_eq_deltaJ] using C3Gauge.loc4Gauge_deltaJ 0 b
  rw [he] at hf hck hs hcpt hS
  refine ⟨⟨hα.1,hα.2,hb0,hf,Loc4Tame157.bddAbove_fieldCkSet hcpt hS hf,hs.1,hs.2.1⟩,?_⟩
  change fieldCkNorm 2 _ _+fieldCombinedSemi 2 (α-1/2) α _ _ ≤ _
  linarith only [hck,hs.2.2]

/-- Graph node CTX-PERS, clause (ii): every actual
outgoing scalar datum on a closed subcone is in Y, with a uniform quantitative
bound from the model tracked quantity and source lower-order data. -/
theorem ctxPers_modelDatum {Λ R a α K M b C u : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hb0 : 0 < b) (hsub : centreTriangle 0 b ⊆ lowerRegion a D)
    (hC : 0 ≤ C) (hTop : truncatedTopTwo α b Ω r φ ≤ ENNReal.ofReal C)
    (hu : u ∈ Ico 0 b) :
    YClass.MemY α (b-u) (fun x => φ (u,u+x)) ∧
      YClass.yNorm α (b-u) (fun x => φ (u,u+x)) ≤ 4*(M+a*K+K+2*C) := by
  obtain ⟨hf,hbound⟩ := ctxPers_scalar_norm hdev hb hd hNorm hα hK ha hb0 hsub hC hTop
  have ht := gtCtInvp_trace hf u hu
  have he : outgoingTraceData (pullbackRhoT φ) u = (fun x => φ (u,u+x)) := by
    funext x
    change φ (rhoTInv (outgoingTracePoint u (u+x))) = φ (u,u+x)
    apply congrArg φ
    ext <;> dsimp [outgoingTracePoint,rhoTInv] <;> ring
  rw [he] at ht
  exact ⟨ht.1,ht.2.trans (by norm_num; linarith only [hbound])⟩

end CriticalCollapse.Pers270
