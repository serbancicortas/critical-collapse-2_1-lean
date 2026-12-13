module

public import CriticalCollapse.Proofs.Znorm186.ScalarH2
public import CriticalCollapse.Proofs.Znorm186.ScalarOperator

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall3 CtxSmall CtxSmall2 SmallSet2.Unique Loc4 Loc4b CentreExt DoubleNull
open Abel GtCt14 Flat
open scoped ENNReal

/-- Graph node C3X-H2: the scalar source is
classically C¹ within the closed triangle in the actual amended ball. -/
theorem c3xH2_scalar_regular {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hδ0 : 0 < δ) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hδ : δ ≤ deltaH2 Λ α (kappa2 t₀ δ F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F))) :
    ContDiffOn ℝ 1 (SmallSet2.scalarSource t₀ δ X) (deltaJ t₀ δ) := by
  let κ := kappa2 t₀ δ F
  let M := bigM2 Λ κ
  let D := deltaJ t₀ δ
  have hκ2 : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M := by
    have h0 := fC2Norm_nonneg t₀ δ F
    have hsq : fC2Norm t₀ δ F^2 ≤ κ^2 := by gcongr
    dsimp [M,bigM2]
    linarith
  have hδB : δ ≤ min 1 (Real.sqrt (2*M))⁻¹ :=
    le_min (hδ.trans (min_le_left _ _))
      (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hb := Loc4Ball156.loc4Ball hΛ hF hM hδB hX
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) D := (loc4Prod_R t₀ hδ0 2 hX.1.1).1
  have hRp : ∀ p ∈ D, loc4R t₀ δ X.1 p ≠ 0 := by
    intro p hp
    have hh := (hb.2.2.2.1 p hp).2.2.1
    linarith
  have hQ := (hR.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).inv hRp
  have hRU : ContDiffOn ℝ 1 (partialU D (loc4R t₀ δ X.1)) D := contDiffOn_dirD (e := (1,0)) hu hR
  have hRV : ContDiffOn ℝ 1 (partialV D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hφU : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD (e := (1,0)) hu hX.1.2.2
  have hφV : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hX.1.2.2
  exact hQ.mul ((hRU.neg.mul hφU).add (hRV.mul hφV))

/-- Graph node C3X-H2: the complete scalar row,
including the datum contribution and the exact source constants. -/
theorem c3xH2_scalar {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hδ : δ ≤ deltaH2 Λ α (kappa2 t₀ δ F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hZ : zTwo α (deltaJ t₀ δ) X ≠ ⊤) :
    zTop 2 α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X).2.2 ≤
      ENNReal.ofReal (cA α*etaJ t₀ δ α 2 F + δ^(1-(α-1/2))*
        (4*(72*bigL2 Λ (kappa2 t₀ δ F)^3+54*smallL2 Λ (kappa2 t₀ δ F)^2*
          (smallL2 Λ (kappa2 t₀ δ F)+3*(zTwo α (deltaJ t₀ δ) X).toReal)))) := by
  let D := deltaJ t₀ δ
  let L := bigL2 Λ (kappa2 t₀ δ F)
  let l := smallL2 Λ (kappa2 t₀ δ F)
  let Z := (zTwo α D X).toReal
  let d := δ^(1-(α-1/2))
  let N := SmallSet2.scalarSource t₀ δ X
  have hδ1 := hδ.trans (min_le_left _ _)
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hN := c3xH2_scalar_regular hΛ hδ0 hF hδ hX
  obtain ⟨hnorm,habs⟩ := c3xH2_scalarFactors hΛ hα hα1 hδ0 hF hδ hX hZ
  have hL0 : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hl0 : 0 ≤ l := (smallL2_pos _ _).le
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hd : 0 ≤ d := Real.rpow_nonneg hδ0.le _
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hsemi : zSemi α D N ≤ ENNReal.ofReal (72*L^3*d) := by
    have hc := (c3xZ1_lipschitz t₀ δ α hδ0 hδ1 hα hα1 N hN).1
    have hsize := ctxL1_c1Semi_le habs
    refine hc.trans ((mul_le_mul' le_rfl hsize).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    dsimp [L,d]
    ring
  have hcore := centreA_add_sideS_second hδ0 hδ1 hα hα1 hF hFH hN
    (lt_of_le_of_lt hsemi ENNReal.ofReal_lt_top) (lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top)
  change zTop 2 α D (fun p => centreA F p+sideS N p) ≤ _
  refine hcore.trans ((add_le_add le_rfl (mul_le_mul' le_rfl
    (add_le_add hsemi (mul_le_mul' le_rfl hnorm)))).trans ?_)
  have hFreal : ENNReal.ofReal (cA α)*holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) = ENNReal.ofReal (cA α*etaJ t₀ δ α 2 F) := by
    rw [etaJ,ENNReal.ofReal_mul hCA,ENNReal.ofReal_toReal hFH.ne]
  rw [hFreal,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    show (4:ENNReal) = ENNReal.ofReal (4:ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_of_eq
  congr 1
  dsimp [L,d]
  ring

end CriticalCollapse.Znorm186
