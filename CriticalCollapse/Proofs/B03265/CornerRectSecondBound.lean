module

public import CriticalCollapse.Proofs.B03265.CornerRectSecondRows
public import CriticalCollapse.Proofs.B03265.CornerRectRowBounds

@[expose] public section
namespace CriticalCollapse.B03265
open Set MeasureTheory AxcK3Verified Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, actual second scalar bound on rectangles
: the full AXC2b mass-profile absorption
bounds all actual second derivatives independently of rectangle aspect
ratio. The triangular P1 row is recovered after the coupled pair. -/
theorem bnc0903_actual_rectangle_second_bound {Λ c x y B L : ℝ}
    (hx : 0 < x) (hy : 0 < y) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hX : IsDoubleNullSolution 2 Λ (cornerNullRectangle c x y) Ω2 r φ)
    (R : Radius 1 (y/2) (x/2) (27/1000))
    (hR : R.r=r ∘ rectangularCornerChart c x y) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hEdgeM : ∀ u ∈ Icc (c-x) c,
      |partialU (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) (u,c)| ≤ B)
    (hEdgeQ : ∀ v ∈ Icc c (c+y),
      |partialV (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) (c,v)| ≤ B)
    (hEdgeP : ∀ u ∈ Icc (c-x) c,
      |partialU (cornerNullRectangle c x y) (partialU (cornerNullRectangle c x y) φ) (u,c)| ≤ B)
    (hSource : ∀ p ∈ cornerNullRectangle c x y,
      |axc2bL1 (cornerNullRectangle c x y) r φ p| ≤ L ∧
      |axc2bL2 (cornerNullRectangle c x y) r φ p| ≤ L) :
    ∀ p ∈ cornerNullRectangle c x y,
      |partialU (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) p| ≤ 17*(B+4*L) ∧
      |partialV (cornerNullRectangle c x y) (partialV (cornerNullRectangle c x y) φ) p| ≤ 17*(B+4*L) ∧
      |partialU (cornerNullRectangle c x y) (partialU (cornerNullRectangle c x y) φ) p| ≤ 17*(B+4*L) := by
  let D := cornerNullRectangle c x y
  let T := partialU D (partialV D φ)
  let Q1 := partialV D (partialV D φ)
  let P1 := partialU D (partialU D φ)
  let S := sSup ((fun p => |T p|) '' D)
  have hr1 : ContDiffOn ℝ 1 r D := hX.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hX.2.2.2.1.of_le (by norm_num)
  have hcT : ContinuousOn T D := (gtCtAxc2b_sources_continuous hX.2.1 hr2 hX.2.2.2.2.1).2.2.1
  have hbdd : BddAbove ((fun p => |T p|) '' D) :=
    (isCompact_Icc.prod isCompact_Icc).bddAbove_image hcT.abs
  have hcorner : (c,c) ∈ D := ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  have hTS (p : ℝ × ℝ) (hp : p ∈ D) : |T p| ≤ S := le_csSup hbdd ⟨p,hp,rfl⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (hTS _ hcorner)
  have hD : 0 ≤ B+4*L := by positivity
  have rows (p : ℝ × ℝ) (hp : p ∈ D) (hne : p ≠ (c,c)) :=
    bnc0903_actual_rectangle_second_rows hx hy hX R hR ⟨hp,hne⟩
  have hQpt (p : ℝ × ℝ) (hp : p ∈ D) (hne : p ≠ (c,c)) :
      |Q1 p| ≤ B+4*L+(11/10:ℝ)*flatMass (p.2-c) (c-p.1) 1 3*S := by
    have hh := bnc0903_rect_half_row_bound (Y := Q1) (H := T)
      (F := fun q => -axc2bL2 D r φ q) hx hy hr1 R hR hp hne false hB hL hS
      (hEdgeQ p.2 hp.2)
      (fun t ht => hTS _ (bnc0903_rect_characteristic_mem hp false (Ioo_subset_Icc_self ht)))
      (by intro t ht; rw [abs_neg]; exact (hSource _
        (bnc0903_rect_characteristic_mem hp false (Ioo_subset_Icc_self ht))).2)
      (by simpa only [characteristicPoint,characteristicLength,Bool.false_eq_true,ite_false,
        mul_neg,sub_eq_add_neg] using (rows p hp hne).2.1)
    simpa only [characteristicLength,Bool.false_eq_true,ite_false] using hh
  have hMpt (p : ℝ × ℝ) (hp : p ∈ D) : |T p| ≤ 2*(B+4*L)+(1/2:ℝ)*S := by
    by_cases hne : p=(c,c)
    · subst p
      exact (hEdgeM c hcorner.1).trans (by nlinarith)
    · have hh := bnc0903_rect_M_row_bound (Y := T) (H := Q1) (F := axc2bL2 D r φ)
        hx hy hr1 R hR hp hne hB hL hD hS (hEdgeM p.1 hp.1)
        (by
          intro t ht
          have hm : (p.1,c+t) ∈ D := bnc0903_rect_characteristic_mem hp true
            (show t ∈ Icc 0 (characteristicLength c true p) from ⟨ht.1.le,ht.2.le⟩)
          have hn : (p.1,c+t) ≠ (c,c) := by
            intro he
            have he' := congrArg Prod.snd he
            change c+t=c at he'
            linarith [ht.1]
          simpa only [add_sub_cancel_left] using hQpt _ hm hn)
        (by intro t ht; exact (hSource _ (bnc0903_rect_characteristic_mem hp true
          (show t ∈ Icc 0 (characteristicLength c true p) from ⟨ht.1.le,ht.2.le⟩))).2)
        (rows p hp hne).1
      nlinarith
  have hSup : S ≤ 2*(B+4*L)+(1/2:ℝ)*S := by
    apply csSup_le
    · exact ⟨_,⟨(c,c),hcorner,rfl⟩⟩
    · rintro z ⟨p,hp,rfl⟩
      exact hMpt p hp
  have hSbound : S ≤ 4*(B+4*L) := by linarith
  intro p hp
  have hTb : |T p| ≤ 17*(B+4*L) := (hTS p hp).trans (hSbound.trans (by nlinarith))
  by_cases hne : p=(c,c)
  · subst p
    exact ⟨hTb,(hEdgeQ c hcorner.2).trans (by nlinarith),(hEdgeP c hcorner.1).trans (by nlinarith)⟩
  have hgap : 0 < (c-p.1)+(p.2-c) := by
    by_contra hn
    have he : p.1=c ∧ p.2=c := by constructor <;> linarith [hp.1.2,hp.2.1]
    exact hne (Prod.ext he.1 he.2)
  have hQmass : flatMass (p.2-c) (c-p.1) 1 3 ≤ 3 := by
    simpa only [div_one] using (bnc0904_flatMass_bounds (by linarith [hp.2.1])
      (by linarith [hp.1.2]) (by linarith [hgap]) (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num)).2
  have hQb : |Q1 p| ≤ 17*(B+4*L) := by
    have hh := hQpt p hp hne
    have hm := mul_le_mul_of_nonneg_right hQmass hS
    nlinarith
  have hPpt := bnc0903_rect_half_row_bound (Y := P1) (H := T) (F := axc2bL1 D r φ)
    hx hy hr1 R hR hp hne true hB hL hS (hEdgeP p.1 hp.1)
    (fun t ht => hTS _ (bnc0903_rect_characteristic_mem hp true (Ioo_subset_Icc_self ht)))
    (fun t ht => (hSource _ (bnc0903_rect_characteristic_mem hp true (Ioo_subset_Icc_self ht))).1)
    (by simpa only [characteristicPoint,characteristicLength,ite_true] using (rows p hp hne).2.2)
  have hPmass : flatMass (c-p.1) (p.2-c) 1 3 ≤ 3 := by
    simpa only [div_one] using (bnc0904_flatMass_bounds (by linarith [hp.1.2])
      (by linarith [hp.2.1]) hgap (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num)).2
  have hPb : |P1 p| ≤ 17*(B+4*L) := by
    simp only [characteristicLength,ite_true] at hPpt
    have hm := mul_le_mul_of_nonneg_right hPmass hS
    nlinarith
  exact ⟨hTb,hQb,hPb⟩

end CriticalCollapse.B03265
