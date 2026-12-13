module

public import CriticalCollapse.Proofs.C3xCont212.Regular3
public import CriticalCollapse.Proofs.SmallSet2.OperatorComparison

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Filter Topology Abel Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Znorm186 Loc4Tame157
open Loc4Thm171 Loc4Inv163
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/--: the source lower-order starting constant P0. -/
noncomputable def pZero (α κ₂ η₂ : ℝ) : ℝ :=
  8*κ₂^2+2*κ₂*cA α*η₂+18*(κ₂+cA α*η₂)^2

/--: the source affine bound T3 star. -/
noncomputable def tThreeStar (Λ α κ₂ η₂ κ₃ η₃ : ℝ) : ℝ :=
  2*(1+74*κ₂)*(κ₃+cA α*η₃)+2*pZero α κ₂ η₂+
    1140*bigL2 Λ κ₂^5+2200*smallL3 Λ α κ₂ η₂^6

/--: C_SN for the scalar correction; U star is
8 L2 T3 star plus 400 L2 to the fourth power. -/
noncomputable def cSN3 (Λ α κ₂ η₂ κ₃ η₃ : ℝ) : ℝ :=
  let T := tThreeStar Λ α κ₂ η₂ κ₃ η₃
  let L := bigL2 Λ κ₂
  let l := smallL3 Λ α κ₂ η₂
  48*L^3+14*(8*L*T+400*L^4)+648*l^2*(l+4*T)

/-- Graph node C3-X, constant scope: the two source
bounds are affine in the order-three data, with coefficients fixed entirely
by Lambda, alpha and the two lower-order data sizes. -/
theorem c3x_constants_affine (Λ α κ₂ η₂ : ℝ) :
    ∃ (A B C E G H : ℝ), ∀ κ₃ η₃ : ℝ,
      tThreeStar Λ α κ₂ η₂ κ₃ η₃ = A*κ₃+B*η₃+C ∧
      cSN3 Λ α κ₂ η₂ κ₃ η₃ = E*κ₃+G*η₃+H := by
  let A := 2*(1+74*κ₂)
  let B := A*cA α
  let C := 2*pZero α κ₂ η₂+1140*bigL2 Λ κ₂^5+2200*smallL3 Λ α κ₂ η₂^6
  let Q := 112*bigL2 Λ κ₂+2592*smallL3 Λ α κ₂ η₂^2
  refine ⟨A,B,C,Q*A,Q*B,48*bigL2 Λ κ₂^3+5600*bigL2 Λ κ₂^4+
    648*smallL3 Λ α κ₂ η₂^3+Q*C,?_⟩
  intro κ₃ η₃
  dsimp [tThreeStar,cSN3,A,B,C,Q]
  constructor <;> ring

/-- Graph node C3-X, quantitative top estimate: the actual unique solution satisfies the source T3-star bound.
After obtaining regularity by equi-Holder compactness, absorption at the
fixed point even gives the stronger bound 2 A3. -/
theorem c3x_topBound {Λ α t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)) :
    ∀ Y ∈ classUJ Λ F t₀ δ,
      topTripleNorm 3 (deltaJ t₀ δ) Y+(zThree α (deltaJ t₀ δ) Y).toReal ≤
        tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F) (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) := by
  let D := deltaJ t₀ δ
  let κ := kappa2 t₀ δ F
  let η := etaJ t₀ δ α 2 F
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hκF : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  have hFH2 := c3x_lowerDatumHolder hδ hα1 hF
  have hdH := hwidth.trans (min_le_left _ _)
  obtain ⟨X,hX,hclass,_,huniq⟩ := C3xH2_198.c3xH2_exists_bounded hΛ hα hα1 hδ hF2 hFH2
    hκ1 hκF le_rfl hdH
  obtain ⟨hr,hw,hp,hz,hz2⟩ := c3x_regular hΛ hα hα1 hδ hF hFH hwidth X hclass
  have heq := SmallSet2.ctxRepr hδ hclass
  have hfix : EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 D ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 D ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 D := heq
  have hT : topTripleNorm 3 D X = topTripleNorm 3 D (gtCt14Map Λ t₀ δ F X) := by
    unfold topTripleNorm
    rw [SmallSet2.gtCt14Uniqueness_orderNorm_congr 4 hfix.1,
      SmallSet2.gtCt14Uniqueness_orderNorm_congr 3 hfix.2.1,
      SmallSet2.gtCt14Uniqueness_orderNorm_congr 3 hfix.2.2]
  have hZ : zThree α D X = zThree α D (gtCt14Map Λ t₀ δ F X) := by
    unfold zThree
    rw [zTop_congr hfix.1 4 α,zTop_congr hfix.2.1 3 α,zTop_congr hfix.2.2 3 α]
  have hstep := (C3xH3Fix205.c3xH3_root hΛ hα hα1 hδ hF hFH hwidth hX hr hw hp hz2 hz.ne).2.2
  rw [← hT,← hZ] at hstep
  have hhalf := c3x_halfMultiplier hα1 hκ1 (show 0 ≤ η from ENNReal.toReal_nonneg) hδ hwidth
  change 4300*smallL3 Λ α κ η^5*δ^(1-(α-1/2)) ≤ 1/2 at hhalf
  have htotal0 : 0 ≤ topTripleNorm 3 D X+(zThree α D X).toReal :=
    add_nonneg (topTripleNorm_nonneg _ _ _) ENNReal.toReal_nonneg
  have hmult := mul_le_mul_of_nonneg_right hhalf htotal0
  have habsorb : topTripleNorm 3 D X+(zThree α D X).toReal ≤
      2*aThree Λ α κ η (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) := by
    change _ ≤ 2*(kappa3 t₀ δ F+cA α*etaJ t₀ δ α 3 F+
      570*bigL2 Λ κ^5+1100*smallL3 Λ α κ η^6)
    change topTripleNorm 3 D X+(zThree α D X).toReal ≤
      kappa3 t₀ δ F+cA α*etaJ t₀ δ α 3 F+570*bigL2 Λ κ^5+1100*smallL3 Λ α κ η^6+
      4300*smallL3 Λ α κ η^5*δ^(1-(α-1/2))*
        (topTripleNorm 3 D X+(zThree α D X).toReal) at hstep
    nlinarith
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hκ0 : 0 ≤ κ := by linarith
  have hκ3 : 0 ≤ kappa3 t₀ δ F := hκ0.trans (le_max_left _ _)
  have hη3 : 0 ≤ etaJ t₀ δ α 3 F := ENNReal.toReal_nonneg
  have hη : 0 ≤ η := ENNReal.toReal_nonneg
  have hP : 0 ≤ pZero α κ η := by dsimp [pZero]; positivity
  have hwide : 2*aThree Λ α κ η (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) ≤
      tThreeStar Λ α κ η (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F) := by
    have hh : 0 ≤ 148*κ*(kappa3 t₀ δ F+cA α*etaJ t₀ δ α 3 F) := by positivity
    dsimp [aThree,tThreeStar]
    nlinarith
  intro Y hY
  obtain ⟨heR,heW,heP⟩ := huniq Y hY
  have htY : topTripleNorm 3 D Y = topTripleNorm 3 D X := by
    unfold topTripleNorm
    rw [SmallSet2.gtCt14Uniqueness_orderNorm_congr 4 heR,
      SmallSet2.gtCt14Uniqueness_orderNorm_congr 3 heW,
      SmallSet2.gtCt14Uniqueness_orderNorm_congr 3 heP]
  have hzY : zThree α D Y = zThree α D X := by
    unfold zThree
    rw [zTop_congr heR 4 α,zTop_congr heW 3 α,zTop_congr heP 3 α]
  rw [htY,hzY]
  exact habsorb.trans hwide

end CriticalCollapse.C3xCont212
