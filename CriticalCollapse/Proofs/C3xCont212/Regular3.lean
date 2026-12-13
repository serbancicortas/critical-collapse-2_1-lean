module

public import CriticalCollapse.Proofs.C3xCont212.Start3
public import CriticalCollapse.Proofs.C3xCont212.Iterate3
public import CriticalCollapse.Proofs.C3xCont212.FieldLimit3
public import CriticalCollapse.Proofs.Loc4Thm171.Iteration

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Znorm186 Loc4Tame157
open Loc4Thm171 Loc4Inv163
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-X, closed-triangle regularity and finite weighted Holder
clauses: every centre solution for C3,beta
data at delta3X has C4/C3/C3 regularity and finite Z3 on the entire closed
triangle. The quantitative affine T3 and scalar-source bounds are separate. -/
theorem c3x_regular {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) :
    ∀ Y ∈ classUJ Λ F t₀ δ,
      ContDiffOn ℝ 4 Y.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 3 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 3 Y.2.2 (deltaJ t₀ δ) ∧
      zThree α (deltaJ t₀ δ) Y < ⊤ ∧
      zTwo α (deltaJ t₀ δ) Y ≤
        ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) := by
  let D := deltaJ t₀ δ
  let κ := kappa2 t₀ δ F
  let M := bigM2 Λ κ
  let Φ := gtCt14Map Λ t₀ δ F
  let X₀ := startTriple Λ t₀ δ F
  let Xs := fun n : ℕ => Φ^[n] X₀
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  have hFH2 := c3x_lowerDatumHolder hδ hα1 hF
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκF : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hκ0 : 0 ≤ κ := by linarith
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M := by
    have h0 := fC2Norm_nonneg t₀ δ F
    dsimp [M,bigM2]
    nlinarith
  have hM4 : 4 ≤ M := by dsimp [M,bigM2]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hdH := hwidth.trans (min_le_left _ _)
  have hd1 : δ ≤ 1 := hdH.trans (min_le_left _ _)
  have hd14 : δ ≤ delta14 M := hdH.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdsqrt : δ ≤ (Real.sqrt (2*M))⁻¹ :=
    hdH.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨_,hdM,hdS,hdC⟩ := delta14_properties hM4 hd14
  have hmd2 := (ball_small_parameters hδ hdM hM).2.2.2
  have hmap : ∀ X ∈ gtCt14Ball Λ t₀ δ F M, Φ X ∈ gtCt14Ball Λ t₀ δ F M := by
    intro X hX
    have hg := gtCt14Map_ballGamma hδ hF2 hmd2 hX
    exact ⟨hg.1,hg.2,gtCt14Map_invariant hδ hdM hdS hF2 hM hX⟩
  have hstart : X₀ ∈ gtCt14Ball Λ t₀ δ F M := startTriple_mem hδ hd1 hF2 hM
  have hball : ∀ n, Xs n ∈ gtCt14Ball Λ t₀ δ F M := by
    intro n
    induction n with
    | zero => exact hstart
    | succ n ih =>
      simpa only [Xs,Function.iterate_succ_apply'] using hmap _ ih
  obtain ⟨hr0,hw0,hp0,hz0⟩ := c3x_start_regular_finite (Λ := Λ) hδ hd1 hα hα1 hF hFH
  let R := max (2*aThree Λ α κ (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F))
    (topTripleNorm 3 D X₀+(zThree α D X₀).toReal)
  have hR0 : 0 ≤ R := le_trans
    (add_nonneg (topTripleNorm_nonneg _ _ _) ENNReal.toReal_nonneg) (le_max_right _ _)
  have hA : 2*aThree Λ α κ (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ≤ R :=
    le_max_left _ _
  have hstart2 : zTwo α D X₀ ≤ ENNReal.ofReal (z2Star Λ α κ (etaJ t₀ δ α 2 F)) := by
    have hs := C3xH2_198.c3xH2_start (Λ := Λ) hα hα1 hδ hd1 hκ1 hκF le_rfl hF2 hFH2
    refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
    have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
    have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
    have hl0 : 0 ≤ smallL2 Λ κ := (smallL2_pos _ _).le
    dsimp [z2Star]
    have hh : 0 ≤ (1+72*κ)*cA α*etaJ t₀ δ α 2 F := by positivity
    nlinarith [pow_nonneg hl0 5,sq_nonneg κ]
  have hhigh : ∀ n,
      ContDiffOn ℝ 4 (Xs n).1 D ∧ ContDiffOn ℝ 3 (Xs n).2.1 D ∧
      ContDiffOn ℝ 3 (Xs n).2.2 D ∧
      zTwo α D (Xs n) ≤ ENNReal.ofReal (z2Star Λ α κ (etaJ t₀ δ α 2 F)) ∧
      zThree α D (Xs n) < ⊤ ∧ topTripleNorm 3 D (Xs n)+(zThree α D (Xs n)).toReal ≤ R := by
    intro n
    induction n with
    | zero => exact ⟨hr0,hw0,hp0,hstart2,hz0,le_max_right _ _⟩
    | succ n ih =>
      have hh := c3x_highInvariant hΛ hα hα1 hδ hF hFH hFH2 hwidth hA
        (hball n) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2.1 ih.2.2.2.2.2
      simpa only [Xs,Function.iterate_succ_apply'] using hh
  obtain ⟨_,X,hX,hlow,hfix⟩ := loc4Thm_picardConverges (isCompact_deltaJ t₀ δ)
    (convex_deltaJ t₀ δ) (uniqueDiffOn_deltaJ t₀ hδ) (subset_closure_interior_deltaJ t₀ hδ)
    (gtCt14Ball Λ t₀ δ F M) Φ (fun Z hZ => hZ.1)
    (fun Zs Z hZs hr hw hp hl => gtCt14Ball_closed Zs Z hZs hr hw hp hl)
    hmap (fun A hA B hB ε he => gtCt14Map_contraction hδ hdM hdC hF2 hM hA hB he) X₀ hstart
  obtain ⟨hclass,huniq,_,_⟩ := gtCt14_of_fixedPoint hΛ hδ hF2 hX.1.1 hX.1.2.1 hX.1.2.2
    (gtCt14Ball_Rpos hδ hmd2 hX) hfix
  let L := bigL2 Λ κ+R
  have hL20 : 0 ≤ bigL2 Λ κ := by dsimp [bigL2,bigM2]; positivity
  have hL0 : 0 ≤ L := add_nonneg hL20 hR0
  have hlowbounds (n : ℕ) := lowOrder_of_ball hδ hΛ hF2 hM (le_min hd1 hdsqrt) (hball n)
  have htop (n : ℕ) : topTripleNorm 3 D (Xs n) ≤ R := by
    have hh := (hhigh n).2.2.2.2.2
    linarith [show 0 ≤ (zThree α D (Xs n)).toReal from ENNReal.toReal_nonneg]
  have br : ∀ n i, i ≤ 4 → fieldOrderNorm i D (Xs n).1 ≤ L := by
    intro n i hi
    by_cases he : i = 4
    · subst i
      have hw := fieldOrderNorm_nonneg 3 D (Xs n).2.1
      have hp := fieldOrderNorm_nonneg 3 D (Xs n).2.2
      have hh := htop n
      dsimp [topTripleNorm] at hh
      dsimp [L]
      linarith
    · exact (hlowbounds n).1 i (by omega) |>.trans (by dsimp [L,bigL2]; linarith)
  have bw : ∀ n i, i ≤ 3 → fieldOrderNorm i D (Xs n).2.1 ≤ L := by
    intro n i hi
    by_cases he : i = 3
    · subst i
      have hr := fieldOrderNorm_nonneg 4 D (Xs n).1
      have hp := fieldOrderNorm_nonneg 3 D (Xs n).2.2
      have hh := htop n
      dsimp [topTripleNorm] at hh
      dsimp [L]
      linarith
    · exact (hlowbounds n).2.1 i (by omega) |>.trans (by dsimp [L,bigL2]; linarith)
  have bp : ∀ n i, i ≤ 3 → fieldOrderNorm i D (Xs n).2.2 ≤ L := by
    intro n i hi
    by_cases he : i = 3
    · subst i
      have hr := fieldOrderNorm_nonneg 4 D (Xs n).1
      have hw := fieldOrderNorm_nonneg 3 D (Xs n).2.1
      have hh := htop n
      dsimp [topTripleNorm] at hh
      dsimp [L]
      linarith
    · exact (hlowbounds n).2.2 i (by omega) |>.trans (by dsimp [L,bigL2]; linarith)
  have bz (n : ℕ) : zThree α D (Xs n) ≤ ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal (hhigh n).2.2.2.2.1.ne]
    apply ENNReal.ofReal_le_ofReal
    have hh := (hhigh n).2.2.2.2.2
    linarith [topTripleNorm_nonneg 3 D (Xs n)]
  have bzr (n : ℕ) : zTop 4 α D (Xs n).1 ≤ ENNReal.ofReal R := by
    have hh : zTop 4 α D (Xs n).1 ≤ zThree α D (Xs n) := by
      unfold zThree
      exact le_trans le_self_add le_self_add
    exact hh.trans (bz n)
  have bzw (n : ℕ) : zTop 3 α D (Xs n).2.1 ≤ ENNReal.ofReal R := by
    have hh : zTop 3 α D (Xs n).2.1 ≤ zThree α D (Xs n) := by
      unfold zThree
      exact le_trans le_add_self le_self_add
    exact hh.trans (bz n)
  have bzp (n : ℕ) : zTop 3 α D (Xs n).2.2 ≤ ENNReal.ofReal R := by
    have hh : zTop 3 α D (Xs n).2.2 ≤ zThree α D (Xs n) := le_add_self
    exact hh.trans (bz n)
  obtain ⟨hrX,σ,hσ,hlr⟩ := c3x_fieldLimit_of_top hδ hd1 hα hα1 hL0 hR0
    (fun n => (hhigh n).1) br bzr hlow.1.tendsto
  obtain ⟨hwX,τ,hτ,hlw⟩ := c3x_fieldLimit_of_top hδ hd1 hα hα1 hL0 hR0
    (fun n => (hhigh (σ n)).2.1) (fun n => bw (σ n)) (fun n => bzw (σ n))
    (uniformJetLimit_subseq hσ (n := 0) hlow.2.1.tendsto)
  obtain ⟨hpX,υ,hυ,hlp⟩ := c3x_fieldLimit_of_top hδ hd1 hα hα1 hL0 hR0
    (fun n => (hhigh (σ (τ n))).2.2.1) (fun n => bp (σ (τ n))) (fun n => bzp (σ (τ n)))
    (uniformJetLimit_subseq hτ (uniformJetLimit_subseq hσ (n := 0) hlow.2.2.tendsto))
  have hzX : zThree α D X < ⊤ :=
    (c3x_zThree_limit (uniformJetLimit_subseq hυ (uniformJetLimit_subseq hτ hlr))
      (uniformJetLimit_subseq hυ hlw) hlp (fun n => bz (σ (τ (υ n))))).trans_lt ENNReal.ofReal_lt_top
  intro Y hY
  obtain ⟨heR,heW,heP⟩ := huniq Y hY
  have hzY : zThree α D Y = zThree α D X := by
    unfold zThree
    rw [zTop_congr heR 4 α,zTop_congr heW 3 α,zTop_congr heP 3 α]
  refine ⟨hrX.congr heR,hwX.congr heW,hpX.congr heP,?_,?_⟩
  · rwa [hzY]
  · exact C3xH2_198.c3xH2_solutionBound hΛ hα hα1 hδ hF2 hFH2 hκ1 hκF le_rfl hdH hY

end CriticalCollapse.C3xCont212
