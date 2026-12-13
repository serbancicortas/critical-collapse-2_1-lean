module

public import CriticalCollapse.Proofs.Znorm186.All
public import CriticalCollapse.Proofs.ReadyD179.Lapse6
public import CriticalCollapse.Proofs.C3xH2_198.Lapse
public import CriticalCollapse.Proofs.C3xH2_198.Radius
public import CriticalCollapse.Proofs.C3xH2_198.Scalar
public import CriticalCollapse.Proofs.C3xH2_198.OneStep
public import CriticalCollapse.Proofs.C3xH2_198.Start

@[expose] public section
namespace CriticalCollapse.C3xH2_198
open Set ZClass ReadyD179 Loc4 Loc4b Flat Abel GtCt14 SmallSet2.Unique
open scoped ENNReal
open CriticalCollapse.Znorm186 hiding c3xH2_radiusFactors c3xH2_radius c3xH2_scalarFactors
  c3xH2_scalar_regular c3xH2_scalar c3xH2_oneStep c3xH2_phiInvariant c3xH2_start
  c3xH2_exists_bounded c3xH2_solutionBound c3xH2_sourceNorm c3xH2_classes
open scoped ENNReal

/-- Graph node C3X-H2: Picard on the actual
closed sublevel set produces the unique classical solution with Z₂≤Z₂*.
The starting and limit steps are proved, not assumptions. -/
theorem c3xH2_exists_bounded {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {κ η : ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ) (hηle : etaJ t₀ δ α 2 F ≤ η) (hwidth : δ ≤ deltaH2 Λ α κ) :
    ∃ X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ κ),
      X ∈ classUJ Λ F t₀ δ ∧
      zTwo α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (z2Star Λ α κ (η)) ∧
      (∀ Y ∈ classUJ Λ F t₀ δ, EqOn Y.1 X.1 (deltaJ t₀ δ) ∧
        EqOn Y.2.1 X.2.1 (deltaJ t₀ δ) ∧ EqOn Y.2.2 X.2.2 (deltaJ t₀ δ)) := by
  let M := bigM2 Λ κ
  let D := deltaJ t₀ δ
  let C := z2Star Λ α κ (η)
  let B : Set Triple := {X | X ∈ gtCt14Ball Λ t₀ δ F M ∧ zTwo α D X ≤ ENNReal.ofReal C}
  have hκ0 : 0 ≤ κ := by linarith
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M := by
    have h0 := fC2Norm_nonneg t₀ δ F
    have hsq : fC2Norm t₀ δ F^2 ≤ κ^2 := by gcongr
    dsimp [M,bigM2]
    linarith
  have hM4 : 4 ≤ M := by dsimp [M,bigM2]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hδ14 : δ ≤ delta14 M := hwidth.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨_hpos,hδM,hδS,hδC⟩ := delta14_properties hM4 hδ14
  have hδ1 : δ ≤ 1 := hwidth.trans (min_le_left _ _)
  have hmd2 := (ball_small_parameters hδ hδM hM).2.2.2
  have hstart := c3xH2_start (Λ := Λ) hα hα1 hδ hδ1 hκ1 hκ2 hηle hF hFH
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hη : 0 ≤ η := le_trans ENNReal.toReal_nonneg hηle
  have hl0 := (smallL2_pos Λ κ).le
  have hstartC : zTwo α D (startTriple Λ t₀ δ F) ≤ ENNReal.ofReal C := by
    refine hstart.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [C,z2Star]
    have hh : 0 ≤ (1+72*κ)*cA α*η := by positivity
    nlinarith [pow_nonneg hl0 5,sq_nonneg κ]
  have hne : B.Nonempty := ⟨startTriple Λ t₀ δ F,startTriple_mem hδ hδ1 hF hM,hstartC⟩
  have hmaps : ∀ X ∈ B, gtCt14Map Λ t₀ δ F X ∈ B := by
    intro X hX
    have hg := gtCt14Map_ballGamma hδ hF hmd2 hX.1
    refine ⟨⟨hg.1,hg.2,gtCt14Map_invariant hδ hδM hδS hF hM hX.1⟩,?_⟩
    exact c3xH2_phiInvariant hΛ hα hα1 hδ hF hFH hκ1 hκ2 hηle hwidth hX.1 hX.2
  have hclosed : ∀ (Xs : ℕ → Triple) (X : Triple), (∀ k, Xs k ∈ B) →
      ContDiffOn ℝ 3 X.1 D → ContDiffOn ℝ 2 X.2.1 D → ContDiffOn ℝ 2 X.2.2 D →
      TripleJetLimit D Xs X → X ∈ B := by
    intro Xs X hXs hr hω hφ hlim
    exact ⟨gtCt14Ball_closed Xs X (fun k => (hXs k).1) hr hω hφ hlim,
      c3xH2_limit hlim (fun k => (hXs k).2)⟩
  obtain ⟨X,hX,hfix⟩ := picard_fixedPoint (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
    (uniqueDiffOn_deltaJ t₀ hδ) (subset_closure_interior_deltaJ t₀ hδ) B (gtCt14Map Λ t₀ δ F)
    (fun X hX => hX.1.1) hclosed hmaps
    (fun X hX Y hY ε he => gtCt14Map_contraction hδ hδM hδC hF hM hX.1 hY.1 he) hne
  have hR := gtCt14Ball_Rpos hδ hmd2 hX.1
  obtain ⟨hclass,huniq,_hconstraints,_hradius⟩ := gtCt14_of_fixedPoint hΛ hδ hF
    hX.1.1.1 hX.1.1.2.1 hX.1.1.2.2 hR hfix
  exact ⟨X,hX.1,hclass,hX.2,huniq⟩

/-- Graph node C3X-H2: every actual U_J solution
has Z₂≤Z₂* under the source threshold; in particular this applies to
any GT-CT-14 choice of Sigma(F), with no finiteness assumption. -/
theorem c3xH2_solutionBound {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {Y : Triple} {κ η : ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hκ1 : 1 ≤ κ) (hκ2 : fC2Norm t₀ δ F ≤ κ) (hηle : etaJ t₀ δ α 2 F ≤ η) (hwidth : δ ≤ deltaH2 Λ α κ) (hY : Y ∈ classUJ Λ F t₀ δ) :
    zTwo α (deltaJ t₀ δ) Y ≤ ENNReal.ofReal (z2Star Λ α κ (η)) := by
  obtain ⟨X,_hX,_hclass,hZ,huniq⟩ := c3xH2_exists_bounded hΛ hα hα1 hδ hF hFH hκ1 hκ2 hηle hwidth
  obtain ⟨hr,hω,hφ⟩ := huniq Y hY
  dsimp [zTwo]
  rw [Znorm186.zTop_congr hr 3 α,Znorm186.zTop_congr hω 2 α,Znorm186.zTop_congr hφ 2 α]
  exact hZ

end CriticalCollapse.C3xH2_198
