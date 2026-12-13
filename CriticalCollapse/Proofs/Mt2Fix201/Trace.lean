module

public import CriticalCollapse.Proofs.Znorm195.AssemblyMT2
public import CriticalCollapse.Proofs.Znorm186.All
public import CriticalCollapse.Proofs.ReadyD179.Consts
public import CriticalCollapse.Proofs.Inv.INVp
public import CriticalCollapse.Proofs.FlAb.Main
public import Mathlib.Data.EReal.Basic

@[expose] public section
namespace CriticalCollapse.Mt2Fix201
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open Loc4Tame157 Znorm186 YClass _root_.CriticalCollapse.Inv
open scoped ENNReal Pointwise

/-- Graph node CTX-MT2: the landed triangles use
identical rho,t coordinates; no change of field coordinates is needed. -/
theorem triangle_eq_deltaJ (t₀ δ : ℝ) : triangle t₀ δ = deltaJ t₀ δ := rfl

/-- Graph node CTX-MT2 (INV′): the vertex-translated
trace on any deltaJ has the source constant four, using the general-t₀
core of landed INV′. -/
theorem trace_mem_bound {α t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hα : 1/2 < α) (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 2 g (deltaJ t₀ δ))
    (hz : zTop 2 α (deltaJ t₀ δ) g ≠ ⊤) :
    MemY α δ (outgoingTraceData g t₀) ∧
      yNorm α δ (outgoingTraceData g t₀) ≤
        4*(fieldCkNorm 2 (deltaJ t₀ δ) g +
          fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) g) := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hs := fieldSemis_le_zTop hu hg ENNReal.toReal_nonneg
    (le_of_eq (ENNReal.ofReal_toReal hz).symm)
  have hb := bddAbove_fieldCkSet (isCompact_deltaJ t₀ δ) hu hg
  have ht := trace_bounds hα hδ hg hb hs.1 hs.2.1 (u₁ := t₀) le_rfl (by linarith)
  rw [show t₀+δ-t₀ = δ by ring] at ht
  have hc := outgoingTraceData_contDiffOn hg (u₁ := t₀) le_rfl (by linarith : t₀ < t₀+δ)
  rw [show t₀+δ-t₀ = δ by ring] at hc
  refine ⟨⟨hc,ht.2.1⟩,?_⟩
  rw [triangle_eq_deltaJ] at ht
  unfold yNorm ySemi
  have hC := fieldCkNorm_nonneg 2 (deltaJ t₀ δ) g
  have hS := fieldCombinedSemi_nonneg 2 (α-1/2) α (deltaJ t₀ δ) g
  linarith [ht.1,ht.2.2]

/-- Graph node CTX-MT2, identity (**): the
actual scalar cone trace is the translated flat cone plus its actual correction,
including the vertex. -/
theorem ctxMt2_trace_identity {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F t₀ δ) :
    ∀ x ∈ Icc (0:ℝ) δ,
      outgoingTraceData X.2.2 t₀ x =
        flatCone 0 (fun s => F (t₀+s)) x +
          outgoingTraceData (sideS (scalarSource t₀ δ X)) t₀ x := by
  intro x hx
  have hp : outgoingTracePoint t₀ (t₀+x) ∈ deltaJ t₀ δ :=
    outgoingTracePoint_mem_triangle le_rfl (by linarith : t₀ < t₀+δ)
      (by linarith [hx.1]) (by linarith [hx.2])
  have he := (ctxRepr hδ hX).2.2 hp
  have htrans := flAb_cone_translation t₀ F x
  simpa only [outgoingTraceData,outgoingTrace,outgoingTracePoint,flatCone] using
    he.trans (congrArg (fun z => z + sideS (scalarSource t₀ δ X)
      (outgoingTracePoint t₀ (t₀+x))) htrans)

/-- Graph node CTX-MT2: the literal extended-real
reading of z₁ ≥ Z₁ entails both nonnegativity and the existing ENNReal bound. -/
theorem levelOne_bound {α t₀ δ z₁ : ℝ} {X : Triple}
    (hz : (levelOneSize α (deltaJ t₀ δ) X : EReal) ≤ (z₁ : EReal)) :
    0 ≤ z₁ ∧ levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z₁ := by
  have h0 : (0:EReal) ≤ (z₁:EReal) := (EReal.coe_ennreal_nonneg _).trans hz
  have hz0 : 0 ≤ z₁ := by exact_mod_cast h0
  refine ⟨hz0,EReal.coe_ennreal_le_coe_ennreal_iff.mp ?_⟩
  simpa only [EReal.coe_ennreal_ofReal,max_eq_left (by exact_mod_cast hz0)] using hz

end CriticalCollapse.Mt2Fix201
