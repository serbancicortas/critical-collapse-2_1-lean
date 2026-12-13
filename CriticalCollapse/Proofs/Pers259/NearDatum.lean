module

public import CriticalCollapse.Proofs.Pers251.Restriction
public import CriticalCollapse.Proofs.Inv.InverseC3
public import CriticalCollapse.Proofs.MiscSmall.WeightedGlue

@[expose] public section

namespace CriticalCollapse.Pers259

open Set CentreExt CextO CextO2 Pers251 ZClass Loc4 Loc4b DoubleNull
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, O1: finite model top₂ on
an old triangle supplies exactly the field class required by INV′. -/
theorem gtCtPersL_jOpen_old_memXAlpha {Λ R a α τ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hτ : τ ∈ Ioo 0 a) (hα : 1/2 < α ∧ α < 1)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤) :
    MemXAlpha α τ (pullbackRhoT φ) := by
  have hsub : centreTriangle 0 τ ⊆ D :=
    fun p hp => (truncatedTriangle_subset_lowerRegion hdev hfill hτ.2 hp).2.2.2
  have hf := contDiffOn_pullbackRhoT (hdev.2.2.2.2.2.1.2.2.2.2.1.mono hsub)
  have hU := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ.1)
  have hA : rhoTDomain (centreTriangle 0 τ) ⊆ closure (interior (rhoTDomain (centreTriangle 0 τ))) :=
    by
      have he := C3Gauge.loc4Gauge_deltaJ 0 τ
      simp only [zero_add] at he
      rw [he]
      exact Loc4b.subset_closure_interior_deltaJ 0 hτ.1
  have hz := Cext206.topTwo_scalar_weightedSize_le hU hA hf (ω := pullbackRhoT (fun p => Real.log (Ω p)))
    (r := pullbackRhoT r) (α := α)
  rw [Znorm186.weightedSize_eq_zTop] at hz
  have hzfin := hz.trans_lt hfin
  have hs := Znorm186.fieldSemis_le_zTop hU hf ENNReal.toReal_nonneg
    (le_of_eq (ENNReal.ofReal_toReal hzfin.ne).symm)
  have hcpt : IsCompact (rhoTDomain (centreTriangle 0 τ)) := by
    rw [rhoTDomain_centreTriangle]
    exact isCompact_sidewaysTriangle 0 τ
  have hb := Loc4Tame157.bddAbove_fieldCkSet hcpt hU hf
  have he : rhoTDomain (centreTriangle 0 τ) = _root_.CriticalCollapse.Inv.triangle 0 τ := by
    simpa only [zero_add, Mt2Fix201.triangle_eq_deltaJ] using (C3Gauge.loc4Gauge_deltaJ 0 τ)
  rw [he] at hf hb hs
  exact ⟨hα.1,hα.2,hτ.1,hf,hb,hs.1,hs.2.1⟩

/-- Graph node GT-CT-PERS-L#J-open, O1: the old part of
an induced outgoing datum lies in 𝒴, with the vertex translated to zero. -/
theorem gtCtPersL_jOpen_old_datum_memY {Λ R a α τ u₁ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hτ : τ ∈ Ioo 0 a) (hα : 1/2 < α ∧ α < 1)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤) (hu : u₁ ∈ Ico 0 τ) :
    YClass.MemY α (τ-u₁) (fun x => φ (u₁,u₁+x)) := by
  have hm := (gtCtInvp_trace (gtCtPersL_jOpen_old_memXAlpha hdev hfill hτ hα hfin) u₁ hu).1
  have he : outgoingTraceData (pullbackRhoT φ) u₁ = fun x => φ (u₁,u₁+x) := by
    funext x
    change φ (rhoTInv (outgoingTracePoint u₁ (u₁+x))) = φ (u₁,u₁+x)
    apply congrArg φ
    ext <;> dsimp [outgoingTracePoint,rhoTInv] <;> ring
  rwa [he] at hm

end CriticalCollapse.Pers259
