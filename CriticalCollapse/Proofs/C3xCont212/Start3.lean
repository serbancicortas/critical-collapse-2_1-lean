module

public import CriticalCollapse.Proofs.C3xH2_198.Root
public import CriticalCollapse.Proofs.C3xH3Fix205.Root
public import CriticalCollapse.Proofs.Cext206.HolderOne
public import CriticalCollapse.Proofs.Loc4Inv163.StartMain

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Znorm186 Loc4Tame157
open scoped ENNReal

/-- Graph node C3-X: C3 data have a finite
order-two beta seminorm on their closed interval, so the landed H2 theorem
applies without an added data hypothesis. -/
theorem c3x_lowerDatumHolder {t₀ δ α : ℝ} (hδ : 0 < δ) (hα1 : α < 1)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ))) :
    holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤ := by
  have hJ : UniqueDiffOn ℝ (Icc t₀ (t₀+δ)) := uniqueDiffOn_Icc (by linarith)
  have h1 : ContDiffOn ℝ 2 (derivWithin F (Icc t₀ (t₀+δ))) (Icc t₀ (t₀+δ)) :=
    hF.derivWithin hJ (by norm_num)
  have h2 : ContDiffOn ℝ 1
      (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) (Icc t₀ (t₀+δ)) := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using
      (h1.derivWithin hJ (by norm_num) : ContDiffOn ℝ 1
        (derivWithin (derivWithin F (Icc t₀ (t₀+δ))) (Icc t₀ (t₀+δ))) (Icc t₀ (t₀+δ)))
  exact Cext206.ctxGc_c1_holder_finite (by linarith) (by linarith) h2

/-- Graph node C3-X, starting step: every C1
function on the fixed positive-width triangle has finite Z norm. -/
theorem c3x_zNorm_finite_of_c1 {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ)) :
    zNorm α (deltaJ t₀ δ) f < ⊤ := by
  obtain ⟨C,hC⟩ := exists_jetDist (isCompact_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ)
    1 hf (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => (0 : ℝ)) (deltaJ t₀ δ))
  have hd := hC.mono (le_max_right (0 : ℝ) C)
  apply lt_of_le_of_lt (CtxSmall3.ctxL1_zNorm_le_four hδ hδ1 hα hα1 (le_max_left 0 C) hf
    (fun p hp => by simpa only [sub_zero] using hd.zero p hp)
    (fun i p hp => by simpa only [sub_zero] using (hd.pd_zero i).zero p hp))
  exact ENNReal.ofReal_lt_top

/-- Graph node C3-X, starting step: the actual GT-CT-14
starting triple is C4/C3/C3 and has finite Z3 under precisely C3,beta data. -/
theorem c3x_start_regular_finite {Λ t₀ δ α : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤) :
    ContDiffOn ℝ 4 (startTriple Λ t₀ δ F).1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 3 (startTriple Λ t₀ δ F).2.1 (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 3 (startTriple Λ t₀ δ F).2.2 (deltaJ t₀ δ) ∧
    zThree α (deltaJ t₀ δ) (startTriple Λ t₀ δ F) < ⊤ := by
  let D := deltaJ t₀ δ
  let A := centreA F
  let a := partialV D A
  let H := startLapseSource Λ t₀ δ F
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hA : ContDiffOn ℝ 3 A D := flACm3_contDiffOn hδ hF
  have ha : ContDiffOn ℝ 2 a D := Calc.contDiffOn_partialV hu hA
  have hH : ContDiffOn ℝ 2 H D := (ha.pow 2).add contDiffOn_const
  have hR : ContDiffOn ℝ 4 (startRadius Λ) D := by
    apply ContDiff.contDiffOn
    unfold startRadius
    fun_prop
  have hW : ContDiffOn ℝ 3 (sideD H) D :=
    (Loc4D3.loc4D hδ (m := 3) (by norm_num) hH).1
  have nzA : zTop 3 α D A < ⊤ :=
    (centreA_third_zTop hδ hα hα1 hF hFH).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFH)
  have na : zNorm α D a < ⊤ := c3x_zNorm_finite_of_c1 hδ hδ1 hα hα1 (ha.of_le (by norm_num))
  have nb : zNorm α D (pd D false a) < ⊤ :=
    c3x_zNorm_finite_of_c1 hδ hδ1 hα hα1 (GC3.pd_contDiffOn hu ha false)
  have nc : zNorm α D (pd D false (pd D false a)) < ⊤ := by
    exact (word_mem_zClass_of_zTop (isCompact_deltaJ t₀ δ) hu [false,false,false] hA nzA).2
  have htt : zNorm α D (partialV D (partialV D H)) < ⊤ := by
    have he : EqOn (partialV D (partialV D H))
        (fun p => pd D false (pd D false (fun q => a q*a q)) p) D := by
      have hs : H = fun p => a p*a p+2*|Λ| := by funext p; dsimp [H,startLapseSource]; ring
      have hfirst : EqOn (partialV D H) (partialV D (fun p => a p*a p)) D := by
        rw [hs]
        intro p hp
        rw [partialV_add hu ((ha.mul ha).differentiableOn two_ne_zero)
          (differentiableOn_const _) hp]
        simp only [partialV, fderivWithin_const_apply, zero_apply, add_zero]
        rfl
      exact partialV_congr hfirst
    have hb := C3xH3_200.norm_pd_mul_two hu ha ha false
      (show 0 ≤ (zNorm α D a).toReal from ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      (by rw [ENNReal.ofReal_toReal na.ne]) (by rw [ENNReal.ofReal_toReal nb.ne])
      (by rw [ENNReal.ofReal_toReal nc.ne]) (by rw [ENNReal.ofReal_toReal na.ne])
      (by rw [ENNReal.ofReal_toReal nb.ne]) (by rw [ENNReal.ofReal_toReal nc.ne])
    rw [zNorm_congr he]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  have hj : ∀ i : Bool, zSemi α D (pd D i H) < ⊤ := by
    intro i
    exact (le_add_self : zSemi α D (pd D i H) ≤ zNorm α D (pd D i H)).trans_lt
      (c3x_zNorm_finite_of_c1 hδ hδ1 hα hα1 (GC3.pd_contDiffOn hu hH i))
  have hω := dThree_zTop hδ hδ1 hα hα1 hH (le_add_self.trans_lt htt)
  have hωfin : zTop 3 α D (sideD H) < ⊤ := by
    apply hω.trans_lt
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hj true,hj false⟩,
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (le_add_self.trans_lt htt),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (le_self_add.trans_lt htt)⟩⟩
  have hrf : zTop 4 α D (startRadius Λ) < ⊤ := by
    apply lt_of_le_of_lt (b := (0 : ℝ≥0∞))
    · unfold zTop
      refine iSup_le fun w => ?_
      have he : EqOn (flatWordDerivative D (List.ofFn w) (startRadius Λ)) (fun _ => 0) D := by
        intro p hp
        rw [flatWord_eq_wordPartial_reverse]
        have hc := GGGou2.wordPartial_eq_canonical hu (subset_closure_interior_deltaJ t₀ hδ)
          (List.ofFn w).reverse hR (by simp)
        rw [hc hp]
        have hs := Loc4Inv163.orderNorm_radius_zero (t₀ := t₀) hδ Λ (show 4 ≥ 4 by omega)
        change Inv.fieldOrderNorm 4 D (startRadius Λ) = 0 at hs
        have hab : (List.ofFn w).reverse.count true+(List.ofFn w).reverse.count false = 4 := by
          have hh := GGGou2.word_counts (List.ofFn w).reverse
          simpa only [List.length_reverse,List.length_ofFn] using hh
        have hR' : ContDiffOn ℝ
            ((List.ofFn w).reverse.count true+(List.ofFn w).reverse.count false : ℕ)
            (startRadius Λ) D := by rw [hab]; exact hR
        have hb := mixed_le_orderNorm (a := (List.ofFn w).reverse.count true)
          (b := (List.ofFn w).reverse.count false) (isCompact_deltaJ t₀ δ) hu hR' hp
        rw [hab,hs] at hb
        exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
      rw [C3Ab3Full.zSemi_congr he,zSemi_const_eq_zero]
    · exact ENNReal.zero_lt_top
  exact ⟨hR,hW,hA,ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hrf,hωfin⟩,nzA⟩⟩

end CriticalCollapse.C3xCont212
