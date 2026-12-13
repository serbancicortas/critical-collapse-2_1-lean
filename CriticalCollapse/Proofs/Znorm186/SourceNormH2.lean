module

public import CriticalCollapse.Proofs.Znorm186.H2FixedPoint
public import CriticalCollapse.Proofs.Znorm186.ScalarRowH2
public import CriticalCollapse.Proofs.Znorm186.JetNorm

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 Loc4 Loc4b Flat Abel GtCt14
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H2: the scalar correction has the
stated full X-alpha norm, with the C2 part estimated separately. -/
theorem c3xH2_sourceNorm {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hδ : δ ≤ deltaH2 Λ α (kappa2 t₀ δ F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hclass : X ∈ classUJ Λ F t₀ δ) :
    fieldCkNorm 2 (deltaJ t₀ δ) (sideS (SmallSet2.scalarSource t₀ δ X)) +
      fieldCombinedSemi 2 (α-1/2) α (deltaJ t₀ δ) (sideS (SmallSet2.scalarSource t₀ δ X)) ≤
      δ^(1-(α-1/2))*(48*bigL2 Λ (kappa2 t₀ δ F)^3+
        4*(72*bigL2 Λ (kappa2 t₀ δ F)^3+54*smallL2 Λ (kappa2 t₀ δ F)^2*
          (smallL2 Λ (kappa2 t₀ δ F)+3*z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)))) := by
  let D := deltaJ t₀ δ
  let L := bigL2 Λ (kappa2 t₀ δ F)
  let l := smallL2 Λ (kappa2 t₀ δ F)
  let C := z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
  let d := δ^(1-(α-1/2))
  let N := SmallSet2.scalarSource t₀ δ X
  let B := 24*L^3
  have hL0 : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hl0 : 0 ≤ l := (smallL2_pos _ _).le
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hκ0 : 0 ≤ kappa2 t₀ δ F := le_trans zero_le_one (le_max_left _ _)
  have hη0 : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hlower0 : 0 ≤ smallL2 Λ (kappa2 t₀ δ F) := (smallL2_pos _ _).le
  have hC0 : 0 ≤ C := by dsimp [C,z2Star]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hd : 0 ≤ d := Real.rpow_nonneg hδ0.le _
  have hδ1 : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hZ := c3xH2_solutionBound hΛ hα hα1 hδ0 hF hFH hδ hclass
  have hZfin : zTwo α D X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZ
  have hZreal : (zTwo α D X).toReal ≤ C := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ
    change (zTwo α D X).toReal ≤ (ENNReal.ofReal C).toReal at hh
    rwa [ENNReal.toReal_ofReal hC0] at hh
  have hN := c3xH2_scalar_regular hΛ hδ0 hF hδ hX
  obtain ⟨hnorm,habs⟩ := c3xH2_scalarFactors hΛ hα hα1 hδ0 hF hδ hX hZfin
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

end CriticalCollapse.Znorm186
