module

public import CriticalCollapse.Proofs.Znorm186.WaveOperator
public import CriticalCollapse.Proofs.Znorm186.FactorsL1
public import CriticalCollapse.Proofs.Znorm186.CentreWords
public import CriticalCollapse.Proofs.GtCt14c.Start

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b Flat Abel GtCt14
open scoped ENNReal

/-- Graph node C3X-H2: the starting radius
has constant third jets, hence zero top Z seminorm. -/
theorem startRadius_zTop {t₀ δ α Λ : ℝ} (hδ : 0 < δ) :
    zTop 3 α (deltaJ t₀ δ) (startRadius Λ) = 0 := by
  apply le_antisymm _ zero_le
  unfold zTop
  refine iSup_le fun w => ?_
  obtain ⟨i,j,k,hw⟩ := word_three w
  rw [hw,flatWord_three]
  have he : EqOn (pd (deltaJ t₀ δ) k (pd (deltaJ t₀ δ) j (pd (deltaJ t₀ δ) i (startRadius Λ))))
      (fun _ => if k then (if j then (if i then 2*|Λ| else 0) else 0) else 0) (deltaJ t₀ δ) :=
    fun p hp => startRadius_pd3 (uniqueDiffOn_deltaJ t₀ hδ) hp k j i
  rw [C3Ab3Full.zSemi_congr he]
  simp [zSemi,holderSemi,weightedSemi]

/-- Graph node C3X-H2: the exact quantitative
starting-iterate bound, under within-J C²,beta data and width at most one. -/
theorem c3xH2_start {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤) :
    zTwo α (deltaJ t₀ δ) (startTriple Λ t₀ δ F) ≤
      ENNReal.ofReal ((1+72*kappa2 t₀ δ F)*cA α*etaJ t₀ δ α 2 F+78*(kappa2 t₀ δ F)^2) := by
  let D := deltaJ t₀ δ
  let κ := kappa2 t₀ δ F
  let A := centreA F
  let a := partialV D A
  let b := partialV D (partialV D A)
  let H := startLapseSource Λ t₀ δ F
  let C := cA α*etaJ t₀ δ α 2 F
  have hκ : 1 ≤ κ := le_max_left _ _
  have hκ0 : 0 ≤ κ := by linarith
  have hκF : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hA : ContDiffOn ℝ 2 A D := (centreA_props hδ hF).1
  have ha : ContDiffOn ℝ 1 a D := contDiffOn_dirD hu hA
  have hH : ContDiffOn ℝ 1 H D := (ha.pow 2).add contDiffOn_const
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hC : 0 ≤ C := mul_nonneg hCA hη
  have ha0 : ∀ p ∈ D, |a p| ≤ κ := fun p hp => (centreA_pd_le hδ hF false hp).trans hκF
  have ha1 : ∀ j : Bool, ∀ p ∈ D, |pd D j a p| ≤ κ :=
    fun j p hp => (centreA_pd2_le hδ hF j false hp).trans hκF
  have na : zNorm α D a ≤ ENNReal.ofReal (4*κ) :=
    CtxSmall3.ctxL1_zNorm_le_four hδ hδ1 hα hα1 hκ0 ha ha0 ha1
  have hCeq : ENNReal.ofReal (cA α)*holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) = ENNReal.ofReal C := by
    dsimp [C,etaJ]
    rw [ENNReal.ofReal_mul hCA,ENNReal.ofReal_toReal hFH.ne]
  have hsA : zTop 2 α D A ≤ ENNReal.ofReal C := by
    refine (iSup_le fun w => centreA_word_zSemi hδ hα hα1 (by norm_num) hF hFH (List.ofFn w) (by simp)).trans_eq hCeq
  have nb : zNorm α D b ≤ ENNReal.ofReal (κ+C) := by
    have hb := (zSemi_vv_le_zTop A).trans hsA
    refine (add_le_add (supNorm_le_ofReal (ha1 false)) hb).trans_eq ?_
    exact (ENNReal.ofReal_add hκ0 hC).symm
  have hHj (j : Bool) : EqOn (pd D j H) (fun p => 2*a p*pd D j a p) D :=
    fun p hp => pd_sq_add_const hu (ha.differentiableOn one_ne_zero) (2*|Λ|) j hp
  have hHfirst : ∀ j : Bool, ∀ p ∈ D, |pd D j H p| ≤ 2*κ^2 := by
    intro j p hp
    rw [hHj j hp,abs_mul,abs_mul,abs_two]
    have hh := mul_le_mul (ha0 p hp) (ha1 j p hp) (abs_nonneg _) hκ0
    nlinarith
  have sH := zSemi_le_three hδ hδ1 hα hα1 (by positivity : 0 ≤ 2*κ^2) hH hHfirst
  have nHt : zNorm α D (partialV D H) ≤ ENNReal.ofReal (8*κ*(κ+C)) := by
    have hn := zNorm_mul3_le_real (α := α) (Ω := D) 2 (4*κ) (κ+C) a b (by positivity) na nb
    have he : EqOn (partialV D H) (fun p => 2*a p*b p) D := hHj false
    rw [zNorm_congr he]
    simpa only [abs_two,show 2*((4*κ)*(κ+C)) = 8*κ*(κ+C) by ring] using hn
  have hω := wave_second_semi hδ hδ1 hα hα1 hH (lt_of_le_of_lt nHt ENNReal.ofReal_lt_top)
  have hd1 : δ^(1-(α-1/2)) ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by linarith)
  have hωb : zTop 2 α D (sideD H) ≤ ENNReal.ofReal (6*κ^2+72*κ*(κ+C)) := by
    refine hω.trans ((add_le_add sH (mul_le_mul' le_rfl nHt)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh := mul_le_mul_of_nonneg_right hd1 (by positivity : 0 ≤ 72*κ*(κ+C))
    nlinarith
  change zTop 3 α D (startRadius Λ)+zTop 2 α D (sideD H)+zTop 2 α D A ≤ _
  rw [startRadius_zTop hδ,zero_add]
  refine (add_le_add hωb hsA).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) hC]
  apply le_of_eq
  congr 1
  dsimp [C,κ]
  ring

end CriticalCollapse.Znorm186
