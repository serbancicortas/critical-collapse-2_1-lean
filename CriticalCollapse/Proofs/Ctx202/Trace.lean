module

public import CriticalCollapse.Proofs.C3xH2_198.Root
public import CriticalCollapse.Proofs.Mt2Fix201.Trace

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 SmallSet2 YClass CtxSmall3 CtxSmall CtxSmall2
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node GT-CT-TR: the classical field norm
and its combined seminorm depend only on the field on its domain. -/
theorem field_norm_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g D) (n : ℕ) (β α : ℝ) :
    fieldCkNorm n D f = fieldCkNorm n D g ∧
      fieldCombinedSemi n β α D f = fieldCombinedSemi n β α D g := by
  have hd (j : ℕ) (p : ℝ × ℝ) (hp : p ∈ D) (d : Fin j → Fin 2) :
      fieldPartial j D f p d = fieldPartial j D g p d := by
    unfold fieldPartial
    rw [iteratedFDerivWithin_congr he hp]
  constructor
  · unfold fieldCkNorm
    congr 1
    ext z
    constructor <;> rintro ⟨j,hj,d,p,hp,rfl⟩
    · exact ⟨j,hj,d,p,hp,congrArg abs (hd j p hp d)⟩
    · exact ⟨j,hj,d,p,hp,congrArg abs (hd j p hp d).symm⟩
  · have hh (d : Fin n → Fin 2) : fieldHolderSetFor n β D f d = fieldHolderSetFor n β D g d := by
      ext z
      simp only [fieldHolderSetFor]
      constructor <;> rintro ⟨p,hp,q,hq,hpq,rfl⟩
      · exact ⟨p,hp,q,hq,hpq,by rw [hd n p hp d,hd n q hq d]⟩
      · exact ⟨p,hp,q,hq,hpq,by rw [hd n p hp d,hd n q hq d]⟩
    have hw (d : Fin n → Fin 2) : fieldWeightedSetFor n α D f d = fieldWeightedSetFor n α D g d := by
      ext z
      simp only [fieldWeightedSetFor]
      constructor <;> rintro ⟨p,hp,q,hq,hρ,hpq,hnear,rfl⟩
      · exact ⟨p,hp,q,hq,hρ,hpq,hnear,by rw [hd n p hp d,hd n q hq d]⟩
      · exact ⟨p,hp,q,hq,hρ,hpq,hnear,by rw [hd n p hp d,hd n q hq d]⟩
    simp only [fieldCombinedSemi,fieldCombinedSet,fieldHolderSemiFor,fieldWeightedSemiFor,hh,hw]

/-- Graph node GT-CT-TR: scalar corrections of two
solutions with the same centre data agree within the closed triangle. -/
theorem correction_congr {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {X Y : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ F t₀ δ)
    (hφ : EqOn X.2.2 Y.2.2 (deltaJ t₀ δ)) :
    EqOn (sideS (scalarSource t₀ δ X)) (sideS (scalarSource t₀ δ Y)) (deltaJ t₀ δ) := by
  intro p hp
  have hx := (ctxRepr hδ hX).2.2 hp
  have hy := (ctxRepr hδ hY).2.2 hp
  linarith [hφ hp]

/-- Graph node GT-CT-TR: every
admissible free kappa2 and eta2 give the exact chained trace estimate,
for every U_J solution, with no ball or finiteness premise on that solution. -/
theorem gtCtTr {Λ α t₀ δ κ η : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ)
    (hη : etaJ t₀ δ α 2 F ≤ η) (hw : δ ≤ deltaH2 Λ α κ)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    yNorm α δ (outgoingTraceData (sideS (scalarSource t₀ δ X)) t₀) ≤
      4*(fieldCkNorm 2 (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X))+
        fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X))) ∧
    4*(fieldCkNorm 2 (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X))+
        fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X))) ≤
      4*(48*bigL2 Λ κ^3+4*(72*bigL2 Λ κ^3+
        54*smallL2 Λ κ^2*(smallL2 Λ κ+3*z2Star Λ α κ η)))*δ^(1-(α-1/2)) := by
  obtain ⟨Y,hYb,hY,hZ,huniq⟩ := C3xH2_198.c3xH2_exists_bounded
    hΛ hα hα1 hδ hF hFH hκ1 hκ2 hη hw
  have he := correction_congr hδ hX hY (huniq X hX).2.2
  have hnorm := field_norm_congr he 2 (α-1/2) α
  have hsource := C3xH2_198.c3xH2_sourceNorm hΛ hα hα1 hδ hF hFH hκ1 hκ2 hη hw hYb hY
  have hδ1 : δ ≤ 1 := hw.trans (min_le_left _ _)
  have hN := C3xH2_198.c3xH2_scalar_regular hΛ hδ hF hκ2 hw hYb
  have hzfin : zTwo α (deltaJ t₀ δ) Y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  obtain ⟨hNt,habs⟩ := C3xH2_198.c3xH2_scalarFactors hΛ hα hα1 hδ hF hκ1 hκ2 hw hYb hzfin
  have hNsemi := (c3xZ1_lipschitz t₀ δ α hδ hδ1 hα hα1 _ hN).1
  have hNbd := hNsemi.trans (mul_le_mul' le_rfl (ctxL1_c1Semi_le habs))
  have hNfin : zSemi α (deltaJ t₀ δ) (scalarSource t₀ δ Y) < ⊤ :=
    lt_of_le_of_lt hNbd (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hS := scalar_second_semi hδ hδ1 hα hα1 hN hNfin
    (lt_of_le_of_lt hNt ENNReal.ofReal_lt_top)
  have hSfin : zTop 2 α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ Y)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨hNfin,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hNt ENNReal.ofReal_lt_top)⟩)).ne hS
  have hSreg := SideS3.gtCtS0_C2 hδ hN
  have hSregX : ContDiffOn ℝ 2 (sideS (scalarSource t₀ δ X)) (deltaJ t₀ δ) :=
    hSreg.congr he
  have hSfinX : zTop 2 α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) ≠ ⊤ := by
    rw [zTop_congr he 2 α]
    exact hSfin
  refine ⟨(Mt2Fix201.trace_mem_bound hα hδ hSregX hSfinX).2,?_⟩
  rw [hnorm.1,hnorm.2]
  nlinarith [hsource]

end CriticalCollapse.Ctx202
