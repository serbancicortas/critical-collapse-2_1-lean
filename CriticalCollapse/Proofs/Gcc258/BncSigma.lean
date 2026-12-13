module

public import CriticalCollapse.Proofs.Gcc258.BncCutoff

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238 Bnc255

/--: Sigma(F) is the unique classical
centre solution on its triangle, selected from the GT-CT-14 class. The
specification below proves that this selection exists on every admissible
interval; values outside the admissible parameter range are unused. -/
noncomputable def bncSigma (Λ : ℝ) (F : ℝ → ℝ) (a δ : ℝ) : Triple :=
  Classical.epsilon (fun X : Triple => X ∈ classUJ Λ F a δ)

/-- Graph node BNC09-01S, Sigma specification:
the source-defined Sigma selection is a classical centre solution, with
C3 scalar/lapse and C4 radius, on every admissible closed triangle. -/
theorem bnc0901S_sigma_spec {Λ A2 a δ : ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hwidth : δ ≤ delta14' (4*(1+|Λ|+A2^2))) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc a (a+δ))) (hn2 : fC2Norm a δ F ≤ A2) :
    bncSigma Λ F a δ ∈ classUJ Λ F a δ ∧
      ContDiffOn ℝ 3 (bncSigma Λ F a δ).2.2 (deltaJ a δ) ∧
      ContDiffOn ℝ 3 (bncSigma Λ F a δ).2.1 (deltaJ a δ) ∧
      ContDiffOn ℝ 4 (bncSigma Λ F a δ).1 (deltaJ a δ) := by
  have hX : bncSigma Λ F a δ ∈ classUJ Λ F a δ := by
    exact Classical.epsilon_spec (by
      obtain ⟨X,hX,_⟩ := bnc0901S_exists_uniformData hΛ hδ hwidth hF hn2
      exact ⟨X,hX⟩)
  have hMF : 4*(1+|Λ|+fC2Norm a δ F^2) ≤ 4*(1+|Λ|+A2^2) := by
    have H := pow_le_pow_left₀ (fC2Norm_nonneg a δ F) hn2 2
    linarith
  obtain ⟨cf,cw,cr,_,_⟩ := bnc0901S_timeJets hΛ hδ hwidth hF hMF hX
  exact ⟨hX,cf,cw,cr⟩

/-- Graph node BNC09-01S(c), all coordinate top jets: the proved radial and time estimates bound every ordered
third scalar/lapse derivative and fourth radius derivative. This uniform
bound supplies the radial continuity estimate needed in clause (b). -/
theorem bnc0901S_coordinateTop {Λ A2 A3 a δ : ℝ}
    (hΛ : Λ < 0) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hδ : 0 < δ)
    (hwidth : δ ≤ delta14' (4*(1+|Λ|+A2^2))) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc a (a+δ)))
    (hn2 : fC2Norm a δ F ≤ A2) (hn3 : fC3Norm a δ F ≤ A3)
    {X : Triple} (hX : X ∈ classUJ Λ F a δ) :
    let M := 4*(1+|Λ|+A2^2)
    let Kt := bncTimeConstant M*A3
    let B := 2*(Kt+bncRadialConstant M*(1+A2))
    0 ≤ Kt ∧ 0 ≤ B ∧
      (∀ p ∈ deltaJ a δ, ∀ i j k : Bool,
        |pd (deltaJ a δ) i (pd (deltaJ a δ) j (pd (deltaJ a δ) k X.2.2)) p| ≤ B) ∧
      (∀ p ∈ deltaJ a δ, ∀ i j k : Bool,
        |pd (deltaJ a δ) i (pd (deltaJ a δ) j (pd (deltaJ a δ) k X.2.1)) p| ≤ B) ∧
      (∀ p ∈ deltaJ a δ, ∀ i j k l : Bool,
        |pd (deltaJ a δ) i (pd (deltaJ a δ) j
          (pd (deltaJ a δ) k (pd (deltaJ a δ) l X.1))) p| ≤ B) := by
  let M := 4*(1+|Λ|+A2^2)
  let Kt := bncTimeConstant M*A3
  let B := 2*(Kt+bncRadialConstant M*(1+A2))
  have hM : 4 ≤ M := by dsimp [M]; nlinarith [abs_nonneg Λ,sq_nonneg A2]
  have hM0 : 0 ≤ M := by linarith
  have hC : 0 ≤ bncRadialConstant M := by unfold bncRadialConstant; positivity
  have hT : 0 ≤ Kt := by
    have H := (bnc0900_constants hM).2.le
    dsimp [Kt,bncTimeConstant]
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hTB : Kt ≤ B := by
    have H := mul_nonneg hC (show 0 ≤ 1+A2 by linarith)
    dsimp [B]
    linarith
  have hMB : 2*Kt+bncRadialConstant M ≤ B := by
    have H := mul_nonneg hC hA2
    dsimp [B]
    nlinarith
  obtain ⟨_,_,_,_,_,br,bm,tf,tm,cf,cw,cr⟩ :=
    bnc0901S_uniformData hΛ hA2 hA3 hδ hwidth hF hn2 hn3 hX
  have hu := uniqueDiffOn_deltaJ a hδ
  have hcl := subset_closure_interior_deltaJ a hδ
  refine ⟨hT,hB,?_,?_,?_⟩
  · exact bnc0901S_thirdWords hu hcl cf br
      (fun p hp i j => (tf p hp i j).trans hTB)
  · exact bnc0901S_thirdWords hu hcl cw
      (fun p hp => ((le_add_of_nonneg_right (abs_nonneg _)).trans (bm p hp)).trans hMB)
      (fun p hp i j => ((le_add_of_nonneg_right (abs_nonneg _)).trans (tm p hp i j true)).trans hTB)
  · exact bnc0901S_fourthWords hu hcl cr
      (fun p hp => ((le_add_of_nonneg_left (abs_nonneg _)).trans (bm p hp)).trans hMB)
      (fun p hp i j k => ((le_add_of_nonneg_left (abs_nonneg _)).trans (tm p hp i j k)).trans hTB)

end CriticalCollapse.Gcc258
