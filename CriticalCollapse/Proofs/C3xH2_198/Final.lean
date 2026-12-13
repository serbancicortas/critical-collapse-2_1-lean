module

public import CriticalCollapse.Proofs.Znorm186.All
public import CriticalCollapse.Proofs.ReadyD179.Lapse6
public import CriticalCollapse.Proofs.C3xH2_198.Lapse
public import CriticalCollapse.Proofs.C3xH2_198.Radius
public import CriticalCollapse.Proofs.C3xH2_198.Scalar
public import CriticalCollapse.Proofs.C3xH2_198.OneStep
public import CriticalCollapse.Proofs.C3xH2_198.Start
public import CriticalCollapse.Proofs.C3xH2_198.Fixed

@[expose] public section
namespace CriticalCollapse.C3xH2_198
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 Loc4 Loc4b Flat Abel GtCt14
open _root_.CriticalCollapse.Inv
open scoped ENNReal
open CriticalCollapse.Znorm186 hiding c3xH2_radiusFactors c3xH2_radius c3xH2_scalarFactors
  c3xH2_scalar_regular c3xH2_scalar c3xH2_oneStep c3xH2_phiInvariant c3xH2_start
  c3xH2_exists_bounded c3xH2_solutionBound c3xH2_sourceNorm c3xH2_classes
open scoped ENNReal

/-- Graph node C3X-H2: the scalar correction has the
stated full X-alpha norm, with the C2 part estimated separately. -/
theorem c3xH2_sourceNorm {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple} {κ η : ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ) (hηle : etaJ t₀ δ α 2 F ≤ η) (hδ : δ ≤ deltaH2 Λ α κ)
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ))
    (hclass : X ∈ classUJ Λ F t₀ δ) :
    fieldCkNorm 2 (deltaJ t₀ δ) (sideS (SmallSet2.scalarSource t₀ δ X)) +
      fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) (sideS (SmallSet2.scalarSource t₀ δ X)) ≤
      δ^(1-(α-1/2))*(48*bigL2 Λ κ^3+
        4*(72*bigL2 Λ κ^3+54*smallL2 Λ κ^2*
          (smallL2 Λ κ+3*z2Star Λ α κ (η)))) := by
  let D := deltaJ t₀ δ
  let L := bigL2 Λ κ
  let l := smallL2 Λ κ
  let C := z2Star Λ α κ (η)
  let d := δ^(1-(α-1/2))
  let N := SmallSet2.scalarSource t₀ δ X
  let B := 24*L^3
  have hL0 : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hl0 : 0 ≤ l := (smallL2_pos _ _).le
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hκ0 : 0 ≤ κ := by linarith
  have hη0 : 0 ≤ η := le_trans ENNReal.toReal_nonneg hηle
  have hlower0 : 0 ≤ smallL2 Λ κ := (smallL2_pos _ _).le
  have hC0 : 0 ≤ C := by dsimp [C,z2Star]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hd : 0 ≤ d := Real.rpow_nonneg hδ0.le _
  have hδ1 : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hZ := c3xH2_solutionBound hΛ hα hα1 hδ0 hF hFH hκ1 hκ2 hηle hδ hclass
  have hZfin : zTwo α D X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  have hZreal : (zTwo α D X).toReal ≤ C := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ
    change (zTwo α D X).toReal ≤ (ENNReal.ofReal C).toReal at hh
    rwa [ENNReal.toReal_ofReal hC0] at hh
  have hN := c3xH2_scalar_regular hΛ hδ0 hF hκ2 hδ hX
  obtain ⟨hnorm,habs⟩ := c3xH2_scalarFactors hΛ hα hα1 hδ0 hF hκ1 hκ2 hδ hX hZfin
  have hnorm' : zNorm α D (partialV D N) ≤ ENNReal.ofReal (6*l^2*(l+3*C)) :=
    hnorm.trans (ENNReal.ofReal_le_ofReal (by gcongr))
  have hlinear : ∀ p ∈ D, |N p| ≤ B*p.1 := by
    intro p hp
    exact radial_bound hδ0 hN (SmallSet2.gtCt14Uniqueness_sourceCentre hδ0 hclass) (habs true) hp
  have hc0 : ∀ g : ℝ × ℝ → ℝ, (∀ p ∈ D, |g p| ≤ B) → SideS.sideC0Norm t₀ δ g ≤ B := by
    intro g hg
    apply csSup_le
    · exact ⟨|g (0,t₀)|, (0,t₀), by exact ⟨le_rfl,by linarith,by simp,by linarith⟩, rfl⟩
    · rintro y ⟨p,hp,rfl⟩
      exact hg p hp
  have hC1 : DsS3.sideC1Norm t₀ δ N ≤ B := by
    apply max_le
    · apply hc0 N
      intro p hp
      exact (hlinear p hp).trans (by nlinarith [hp.2.1])
    · exact max_le (hc0 _ (habs true)) (hc0 _ (habs false))
  have hj := sideS_jetBound_two hδ0 (by linarith : δ ≤ 2) hB0 hB0 hN hlinear hC1
  have hreg := SideS3.gtCtS0_C2 hδ0 hN
  have hck : fieldCkNorm 2 D (sideS N) ≤ 48*L^3*δ := by
    have he : (2*B+2*B)*(δ/2) = 48*L^3*δ := by dsimp [B]; ring
    rw [he] at hj
    exact fieldCkNorm_le_of_jetDist hu hreg (by positivity) hj
  have hδpow : δ ≤ d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (show 1-(α-1/2) ≤ 1 by linarith)
  have hck' : fieldCkNorm 2 D (sideS N) ≤ 48*L^3*d := hck.trans (by gcongr)
  have hsemi : zSemi α D N ≤ ENNReal.ofReal (72*L^3*d) := by
    have hc := (c3xZ1_lipschitz t₀ δ α hδ0 hδ1 hα hα1 N hN).1
    refine hc.trans ((mul_le_mul' le_rfl (ctxL1_c1Semi_le habs)).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    dsimp [L,d]
    ring
  have htop := scalar_second_semi hδ0 hδ1 hα hα1 hN
    (lt_of_le_of_lt hsemi ENNReal.ofReal_lt_top) (lt_of_le_of_lt hnorm' ENNReal.ofReal_lt_top)
  have htop' : zTop 2 α D (sideS N) ≤ ENNReal.ofReal (d*4*(72*L^3+54*l^2*(l+3*C))) := by
    refine htop.trans ((mul_le_mul' le_rfl (add_le_add hsemi (mul_le_mul' le_rfl hnorm'))).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      show (4:ENNReal) = ENNReal.ofReal (4:ℝ) by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    apply le_of_eq
    congr 1
    dsimp [d]
    ring
  have hseminorm := (fieldSemis_le_zTop hu hreg (by positivity) htop').2.2
  have hh := add_le_add hck' hseminorm
  change fieldCkNorm 2 D (sideS N) + fieldCombinedSemi 2 (α-1/2) α D (sideS N) ≤ _
  refine hh.trans (le_of_eq ?_)
  dsimp [L,l,C,d]
  ring

/-- Graph node C3X-H2: every actual solution
has its radius order-three and lapse order-two derivatives in the exact Z class,
and its scalar lies in the classical X-alpha carrier on the translated domain. -/
theorem c3xH2_classes {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple} {κ η : ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ) (hηle : etaJ t₀ δ α 2 F ≤ η) (hwidth : δ ≤ deltaH2 Λ α κ)
    (hX : X ∈ classUJ Λ F t₀ δ) :
    (∀ w : List Bool, w.length = 3 → flatWordDerivative (deltaJ t₀ δ) w X.1 ∈ zClassSet α (deltaJ t₀ δ)) ∧
    (∀ w : List Bool, w.length = 2 → flatWordDerivative (deltaJ t₀ δ) w X.2.1 ∈ zClassSet α (deltaJ t₀ δ)) ∧
    ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ) ∧
    BddAbove (fieldCkSet 2 (deltaJ t₀ δ) X.2.2) ∧
    BddAbove (fieldHolderSet 2 (α-1/2) (deltaJ t₀ δ) X.2.2) ∧
    BddAbove (fieldWeightedSet 2 α (deltaJ t₀ δ) X.2.2) := by
  let D := deltaJ t₀ δ
  let C := z2Star Λ α κ (η)
  have hc := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hZ := c3xH2_solutionBound hΛ hα hα1 hδ hF hFH hκ1 hκ2 hηle hwidth hX
  have hfin : zTwo α D X < ⊤ := lt_of_le_of_lt hZ ENNReal.ofReal_lt_top
  have hr : zTop 3 α D X.1 < ⊤ := (le_self_add.trans le_self_add).trans_lt hfin
  have hω : zTop 2 α D X.2.1 < ⊤ := (le_add_self.trans le_self_add).trans_lt hfin
  have hφ : zTop 2 α D X.2.2 ≤ ENNReal.ofReal C := le_add_self.trans hZ
  have hκ0 : 0 ≤ κ := by linarith
  have hη0 : 0 ≤ η := le_trans ENNReal.toReal_nonneg hηle
  have hlower0 : 0 ≤ smallL2 Λ κ := (smallL2_pos _ _).le
  have hC0 : 0 ≤ C := by
    have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
    dsimp [C,z2Star]
    positivity
  have hsem := fieldSemis_le_zTop hu hX.2.2.1 hC0 hφ
  refine ⟨?_,?_,hX.2.2.1,Loc4Tame157.bddAbove_fieldCkSet hc hu hX.2.2.1,hsem.1,hsem.2.1⟩
  · intro w hw
    apply word_mem_zClass_of_zTop hc hu w
    · simpa [hw] using hX.1
    · simpa only [hw] using hr
  · intro w hw
    apply word_mem_zClass_of_zTop hc hu w
    · simpa [hw] using hX.2.1
    · simpa only [hw] using hω

end CriticalCollapse.C3xH2_198
