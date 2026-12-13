module

public import CriticalCollapse.Proofs.Gcc258.BncTop
public import CriticalCollapse.Proofs.Gcc258.Centre

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique CentreExt Bnc238 Bnc255

/-- Graph node BNC09-01S, the solution Sigma:
uniform datum controls produce the actual unique centre solution, with
classical C³ scalar/lapse and C⁴ radius on the closed triangle. The frozen
double-null solution conclusion is derived, rather than assumed. -/
theorem bnc0901S_exists_uniformData {Λ A2 t₀ δ : ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hwidth : δ ≤ delta14' (4*(1+|Λ|+A2^2))) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ))) (hn2 : fC2Norm t₀ δ F ≤ A2) :
    ∃ X : Triple, X ∈ classUJ Λ F t₀ δ ∧
      (∀ Y ∈ classUJ Λ F t₀ δ, EqOn Y.1 X.1 (deltaJ t₀ δ) ∧
        EqOn Y.2.1 X.2.1 (deltaJ t₀ δ) ∧ EqOn Y.2.2 X.2.2 (deltaJ t₀ δ)) ∧
      ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) ∧
      IsDoubleNullSolution 3 Λ (centreTriangle t₀ (t₀+δ))
        (fun p => Real.exp (toNullField X.2.1 p)) (toNullField X.1) (toNullField X.2.2) := by
  let M := 4*(1+|Λ|+A2^2)
  have hM : 4*(1+|Λ|) ≤ M := by dsimp [M]; nlinarith [sq_nonneg A2]
  have hMF : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M := by
    have H := pow_le_pow_left₀ (fC2Norm_nonneg t₀ δ F) hn2 2
    dsimp [M]
    linarith
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hd := (delta14'_spec hM0 hwidth).1
  obtain ⟨_,_,H⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  obtain ⟨S,hS,_⟩ := H t₀ δ hδ hd
  have HS := hS F (hF.of_le (by norm_num)) hMF
  obtain ⟨cf,cw,cr,_,_⟩ := bnc0901S_timeJets hΛ hδ hwidth hF hMF HS.2.2.1
  exact ⟨S F,HS.2.2.1,HS.2.2.2.1,cf,cw,cr,
    gtContC_nullSolution (by norm_num) hΛ hδ HS.2.2.1 cr cw cf⟩

/-- Graph node BNC09-01S, logarithmic Sigma: for every admissible interval and small family parameter, the
source centre solution really exists and is unique in its classical class.
The epsilon_b<=1 normalization is explicit in this partial specialization. -/
theorem bnc0901S_exists_smallParameters {c Λ εa εb ε uIn t₀ δ : ℝ}
    (hc : 0 ≤ c) (hΛ : Λ < 0) (hεa : 0 < εa) (hε : ε ∈ Icc εa εb)
    (hεb : εb ≤ 1) (huIn : |uIn| < 1)
    (hδ : 0 < δ) (ht₀ : uIn ≤ t₀) (htop : t₀+δ ≤ Elem.uEps ε/2)
    (hwidth : δ ≤ bncLeftWidth c Λ uIn εa εb) :
    ∃ X : Triple, X ∈ classUJ Λ (bncCentreDatum c ε) t₀ δ ∧
      (∀ Y ∈ classUJ Λ (bncCentreDatum c ε) t₀ δ, EqOn Y.1 X.1 (deltaJ t₀ δ) ∧
        EqOn Y.2.1 X.2.1 (deltaJ t₀ δ) ∧ EqOn Y.2.2 X.2.2 (deltaJ t₀ δ)) ∧
      ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) ∧
      IsDoubleNullSolution 3 Λ (centreTriangle t₀ (t₀+δ))
        (fun p => Real.exp (toNullField X.2.1 p)) (toNullField X.1) (toNullField X.2.2) := by
  obtain ⟨hF,hn2,_⟩ := bnc0901S_datumBounds_smallParameters hc hεa hε.1
    (hε.2.trans hεb) huIn hδ ht₀ htop
  exact bnc0901S_exists_uniformData hΛ hδ
    (hwidth.trans (min_le_left _ _)) hF hn2

end CriticalCollapse.Gcc258
