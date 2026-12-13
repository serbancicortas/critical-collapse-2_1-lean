module

public import CriticalCollapse.Proofs.C3x213.ScalarCk3
public import CriticalCollapse.Proofs.C3xCont212.ScalarClass3
public import CriticalCollapse.Proofs.C3xCont212.MetricSemi3
public import CriticalCollapse.Proofs.C3xCont212.ScalarFinalSemi3

@[expose] public section
namespace CriticalCollapse.C3x213
open Set Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Loc4Tame157 Znorm186 Abel
open Loc4Thm171 Loc4Inv163 C3xCont212
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-X, clause (c): for the
bounded centre solution, the scalar correction `S[N]` has
`‖S[N]‖_{𝒳³_α} ≤ C_SN δ^{1-β}`; the classical `C³` part is `≤ 2δU*`
and the Hölder part is `≤ δ^{1-β}(12U* + 648𝔩₃²(𝔩₃+4T₃*))`. -/
theorem c3x_scalarCorrection {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hball : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hclass : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ 3 (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) (deltaJ t₀ δ) ∧
    zTop 3 α (deltaJ t₀ δ) (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) < ⊤ ∧
    x3AlphaNorm α t₀ δ (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) ≤
      cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
        δ^(1-(α-1/2)) := by
  let D := deltaJ t₀ δ
  let L := bigL2 Λ (kappa2 t₀ δ F)
  let l := smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
  let T := topTripleNorm 3 D X
  let Tstar := tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
    (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F)
  let d := δ^(1-(α-1/2))
  let N := SmallSet2.Unique.scalarSource t₀ δ X
  obtain ⟨hr,hw,hp,hz3,hz2⟩ := c3x_regular hΛ hα hα1 hδ hF hFH hwidth X hclass
  have ht := c3x_topBound hΛ hα hα1 hδ hF hFH hwidth X hclass
  have hT0 : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hZ0 : 0 ≤ (zThree α D X).toReal := ENNReal.toReal_nonneg
  have hT : T ≤ Tstar := by dsimp [Tstar,T] at ht ⊢; linarith
  have hL : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hl : 0 ≤ l := by
    have hκ : 1 ≤ kappa2 t₀ δ F := le_max_left _ _
    have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
    obtain ⟨h16,_,_⟩ := C3xH3_200.smallL3_bounds (Λ := Λ) hκ hα1 hη
    dsimp [l]
    linarith
  have hd1 : δ ≤ 1 := by
    unfold delta3X deltaH2 at hwidth
    exact hwidth.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdd : δ ≤ d := by
    have h := Real.rpow_le_rpow_of_exponent_ge hδ hd1
      (show 1-(α-1/2) ≤ 1 by linarith)
    simpa only [Real.rpow_one] using h
  have hd0 : 0 ≤ d := Real.rpow_nonneg hδ.le _
  -- Hölder part
  have hsemi := c3x_scalarCorrectionSemi hΛ hα hα1 hδ hF hFH hwidth hball hclass
  -- classical C³ part
  have hsrc := (c3xH3_sourceOrderBounds hΛ hδ hF hwidth hball hr hw hp).2.2
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ bigM2 Λ (kappa2 t₀ δ F) := by
    have hh := fC2Norm_nonneg t₀ δ F
    have hκF : fC2Norm t₀ δ F ≤ kappa2 t₀ δ F := le_max_right _ _
    dsimp [bigM2]
    nlinarith
  have hdB : δ ≤ min 1 (Real.sqrt (2*bigM2 Λ (kappa2 t₀ δ F)))⁻¹ := by
    unfold delta3X deltaH2 at hwidth
    exact le_min (hwidth.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hwidth.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hb := Loc4Ball156.loc4Ball hΛ hF2 hM hdB hball
  have hRp : ∀ p ∈ D, 0 < loc4R t₀ δ X.1 p := by
    intro p hp'
    have hh := (hb.2.2.2.1 p hp').2.2.1
    linarith
  have hN : ContDiffOn ℝ 2 N D :=
    (loc4Tame_sourcesRegular (Λ := Λ) hδ (m := 3) le_rfl hr hw hp hRp).2.2
  have hU0 : 0 ≤ 8*L*T+400*L^4 := by positivity
  have hck := c3x_scalarCkBound hδ hd1 hclass hN hU0 hsrc
  have hψ3 : ContDiffOn ℝ 3 (sideS N) D := SmallSet2.loc4S_regularity hδ (m := 3) (by norm_num) hN
  have hzfin : zTop 3 α D (sideS N) < ⊤ :=
    lt_of_le_of_lt (c3x_scalarThirdSemi hΛ hα hα1 hδ hF hwidth hball hr hw hp hz2 hz3)
      ENNReal.ofReal_lt_top
  refine ⟨hψ3, hzfin, ?_⟩
  change fieldCkNorm 3 D (sideS N) ≤ 2*δ*(8*L*T+400*L^4) at hck
  change fieldCkNorm 3 D (sideS N) + fieldCombinedSemi 3 (α-1/2) α D (sideS N) ≤ _
  change fieldCombinedSemi 3 (α-1/2) α D (sideS N) ≤
    d*(12*(8*L*Tstar+400*L^4)+648*l^2*(l+4*Tstar)) at hsemi
  have hU : 8*L*T+400*L^4 ≤ 8*L*Tstar+400*L^4 := by
    nlinarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 8*L)]
  have hck' : fieldCkNorm 3 D (sideS N) ≤ d*(2*(8*L*Tstar+400*L^4)) := by
    refine hck.trans ?_
    have hUs0 : 0 ≤ 8*L*Tstar+400*L^4 := le_trans hU0 hU
    nlinarith [mul_le_mul_of_nonneg_left hU (by positivity : (0:ℝ) ≤ 2*δ),
      mul_le_mul_of_nonneg_right hdd (by positivity : (0:ℝ) ≤ 2*(8*L*Tstar+400*L^4))]
  have hcs : cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) =
      48*L^3+14*(8*L*Tstar+400*L^4)+648*l^2*(l+4*Tstar) := rfl
  rw [hcs]
  have hL3 : 0 ≤ d*(48*L^3) := by positivity
  nlinarith

/-- Graph node C3-X (proof L.374–394): let `Λ < 0`,
`α ∈ (1/2,1)`, `β = α-1/2`, `0 < δ ≤ δ_{3X}` and `F ∈ C^{3,β}(J)`. Then the
GT-CT-14 solution `Σ(F)` (the fixed point in `𝔅(𝐌)`, also the unique element
of `𝒰_J`) satisfies (a) `Σ(F) ∈ C⁴×C³×C³` on the closed triangle;
(b) `T₃(Σ(F)) ≤ T₃*`, in particular `‖φ‖_{𝒳³_α} ≤ L₂+T₃*` and the top
radius/lapse Hölder seminorms (ordinary plus weighted) sum to `≤ T₃*`;
(c) `‖S[N]‖_{𝒳³_α} ≤ C_SN δ^{1-β} ≤ C_SN δ^θ`, `θ = (1-α)/2`;
and `Z₂(Σ(F)) ≤ Z₂*`. -/
theorem c3x_centreEstimate {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) :
    ∃ X : Triple, X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)) ∧
      EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ) ∧
      X ∈ classUJ Λ F t₀ δ ∧
      (∀ Y ∈ classUJ Λ F t₀ δ,
        EqOn X.1 Y.1 (deltaJ t₀ δ) ∧
        EqOn X.2.1 Y.2.1 (deltaJ t₀ δ) ∧
        EqOn X.2.2 Y.2.2 (deltaJ t₀ δ)) ∧
      -- (a)
      ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧
      -- (b)
      zThree α (deltaJ t₀ δ) X < ⊤ ∧
      topTripleNorm 3 (deltaJ t₀ δ) X + (zThree α (deltaJ t₀ δ) X).toReal ≤
        tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
          (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ∧
      x3AlphaNorm α t₀ δ X.2.2 ≤
        bigL2 Λ (kappa2 t₀ δ F) +
          tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
            (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ∧
      fieldCombinedSemi 4 (α-1/2) α (deltaJ t₀ δ) X.1 +
          fieldCombinedSemi 3 (α-1/2) α (deltaJ t₀ δ) X.2.1 ≤
        tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
          (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ∧
      -- (c)
      ContDiffOn ℝ 3 (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) (deltaJ t₀ δ) ∧
      zTop 3 α (deltaJ t₀ δ) (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) < ⊤ ∧
      x3AlphaNorm α t₀ δ (sideS (SmallSet2.Unique.scalarSource t₀ δ X)) ≤
        cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
          δ^(1-(α-1/2)) ∧
      cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
          δ^(1-(α-1/2)) ≤
        cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
          δ^((1-α)/2) ∧
      -- Z₂
      zTwo α (deltaJ t₀ δ) X ≤
        ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) := by
  let κ := kappa2 t₀ δ F
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκF : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  have hFH2 := c3x_lowerDatumHolder hδ hα1 hF
  obtain ⟨X,hball,hX,_,huniq⟩ := C3xH2_198.c3xH2_exists_bounded hΛ hα hα1 hδ hF2 hFH2
    hκ1 hκF le_rfl (hwidth.trans (min_le_left _ _))
  obtain ⟨hr,hw,hp,hz3,hz2⟩ := c3x_regular hΛ hα hα1 hδ hF hFH hwidth X hX
  have htop := c3x_topBound hΛ hα hα1 hδ hF hFH hwidth X hX
  have hrep := SmallSet2.ctxRepr hδ hX
  have hfix : EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ) :=
    ⟨fun p hp => hrep.1 hp, fun p hp => hrep.2.1 hp, fun p hp => hrep.2.2 hp⟩
  have hscal := c3x_scalarCorrection hΛ hα hα1 hδ hF hFH hwidth hball hX
  have hd1 : δ ≤ 1 := by
    unfold delta3X deltaH2 at hwidth
    exact hwidth.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hT0 : 0 ≤ tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
      (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) :=
    le_trans (add_nonneg (topTripleNorm_nonneg 3 _ X) ENNReal.toReal_nonneg) htop
  have hL : 0 ≤ bigL2 Λ κ := by dsimp [bigL2,bigM2]; positivity
  have hl : 0 ≤ smallL3 Λ α κ (etaJ t₀ δ α 2 F) := by
    have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
    obtain ⟨h16,_,_⟩ := C3xH3_200.smallL3_bounds (Λ := Λ) hκ1 hα1 hη
    linarith
  have hC0 : 0 ≤ cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F)
      (etaJ t₀ δ α 3 F) := by
    dsimp only [cSN3]
    positivity
  have hθ : cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
        δ^(1-(α-1/2)) ≤
      cSN3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) *
        δ^((1-α)/2) := by
    apply mul_le_mul_of_nonneg_left _ hC0
    exact Real.rpow_le_rpow_of_exponent_ge hδ hd1 (by linarith)
  refine ⟨X,hball,hfix.1,hfix.2.1,hfix.2.2,hX,fun Y hY => ?_,hr,hw,hp,hz3,htop,
    c3x_scalarX3Bound hΛ hα hα1 hδ hF hFH hwidth X hX,
    c3x_metricTopSemi hΛ hα hα1 hδ hF hFH hwidth X hX,hscal.1,hscal.2.1,hscal.2.2,hθ,hz2⟩
  obtain ⟨hR,hW,hP⟩ := huniq Y hY
  exact ⟨hR.symm,hW.symm,hP.symm⟩

end CriticalCollapse.C3x213
