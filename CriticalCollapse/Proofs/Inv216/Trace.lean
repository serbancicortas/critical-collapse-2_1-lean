module

public import CriticalCollapse.Proofs.Inv216.Defs
public import CriticalCollapse.Proofs.Ctx202.Trace
public import CriticalCollapse.Proofs.GtCore148.CentreObjects

/-!
# GT-CT-MAIN#invariance: the cone trace `𝒦(F)` lies in `𝒴_α` with the TR bound

GT-CT-TR as landed gives only the norm bound; the node also
needs membership `𝒦(F) ∈ 𝒴_α([0,δ])` (to apply `𝔄⁻¹`), which the proof of the landed
`gtCtTr` produces and discards.  The same proof is replayed here keeping the membership.
-/

@[expose] public section
namespace CriticalCollapse.Inv216
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 SmallSet2 YClass CtxSmall3 CtxSmall CtxSmall2
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- The landed `Ctx202.gtCtTr` constant is `4 C_SN2`. -/
theorem four_cSN2_eq (Λ α κ η : ℝ) :
    4 * (48 * bigL2 Λ κ ^ 3 + 4 * (72 * bigL2 Λ κ ^ 3 +
      54 * smallL2 Λ κ ^ 2 * (smallL2 Λ κ + 3 * z2Star Λ α κ η))) = 4 * cSN2 Λ α κ η := by
  unfold cSN2; ring

/-- `K(F) = S[N](t₀,·)` is the outgoing trace, translated to the vertex, of `S[N]`; at
`t₀ = 0` it is `centreCorrection`. -/
theorem centreCorrection_eq (δ : ℝ) (X : Triple) :
    GtCore148.centreCorrection δ X =
      outgoingTraceData (sideS (SmallSet2.scalarSource 0 δ X)) 0 := by
  funext v
  simp only [GtCore148.centreCorrection, outgoingTraceData, outgoingTrace, outgoingTracePoint]
  have h1 : ((0:ℝ) + v - 0) / 2 = v / 2 := by ring
  have h2 : ((0:ℝ) + (0 + v)) / 2 = v / 2 := by ring
  rw [h1, h2]
  rfl

/-- Graph node GT-CT-TR with membership: for every admissible
free `κ₂, η₂` the cone trace `𝒦(F)` of every `𝒰_J` solution lies in `𝒴_α([0,δ])` with
`‖𝒦(F)‖_𝒴 ≤ 4 C_SN2(κ₂,η₂) δ^{1-β}`. -/
theorem cone_trace_memY {Λ α δ κ η : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc 0 (0+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc 0 (0+δ))
      (iteratedDerivWithin 2 F (Icc 0 (0+δ))) < ⊤)
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm 0 δ F ≤ κ)
    (hη : etaJ 0 δ α 2 F ≤ η) (hw : δ ≤ deltaH2 Λ α κ)
    {X : Triple} (hX : X ∈ classUJ Λ F 0 δ) :
    MemY α δ (GtCore148.centreCorrection δ X) ∧
      yNorm α δ (GtCore148.centreCorrection δ X) ≤
        4 * cSN2 Λ α κ η * δ ^ (1 - (α - 1/2)) := by
  rw [centreCorrection_eq]
  obtain ⟨Y,hYb,hY,hZ,huniq⟩ := C3xH2_198.c3xH2_exists_bounded
    hΛ hα hα1 hδ hF hFH hκ1 hκ2 hη hw
  have he := Ctx202.correction_congr hδ hX hY (huniq X hX).2.2
  have hnorm := Ctx202.field_norm_congr he 2 (α-1/2) α
  have hsource := C3xH2_198.c3xH2_sourceNorm hΛ hα hα1 hδ hF hFH hκ1 hκ2 hη hw hYb hY
  have hδ1 : δ ≤ 1 := hw.trans (min_le_left _ _)
  have hN := C3xH2_198.c3xH2_scalar_regular hΛ hδ hF hκ2 hw hYb
  have hzfin : zTwo α (deltaJ 0 δ) Y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  obtain ⟨hNt,habs⟩ := C3xH2_198.c3xH2_scalarFactors hΛ hα hα1 hδ hF hκ1 hκ2 hw hYb hzfin
  have hNsemi := (c3xZ1_lipschitz 0 δ α hδ hδ1 hα hα1 _ hN).1
  have hNbd := hNsemi.trans (mul_le_mul' le_rfl (ctxL1_c1Semi_le habs))
  have hNfin : zSemi α (deltaJ 0 δ) (scalarSource 0 δ Y) < ⊤ :=
    lt_of_le_of_lt hNbd (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hS := scalar_second_semi hδ hδ1 hα hα1 hN hNfin
    (lt_of_le_of_lt hNt ENNReal.ofReal_lt_top)
  have hSfin : zTop 2 α (deltaJ 0 δ) (sideS (scalarSource 0 δ Y)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨hNfin,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hNt ENNReal.ofReal_lt_top)⟩)).ne hS
  have hSreg := SideS3.gtCtS0_C2 hδ hN
  have hSregX : ContDiffOn ℝ 2 (sideS (scalarSource 0 δ X)) (deltaJ 0 δ) :=
    hSreg.congr he
  have hSfinX : zTop 2 α (deltaJ 0 δ) (sideS (scalarSource 0 δ X)) ≠ ⊤ := by
    rw [zTop_congr he 2 α]
    exact hSfin
  have hmb := Mt2Fix201.trace_mem_bound hα hδ hSregX hSfinX
  refine ⟨hmb.1, ?_⟩
  rw [hnorm.1,hnorm.2] at hmb
  have h4 := four_cSN2_eq Λ α κ η
  rw [← h4]
  nlinarith [hsource, hmb.2]

end CriticalCollapse.Inv216
