module

public import CriticalCollapse.Proofs.Gcc258.BncSmall
public import CriticalCollapse.Proofs.Gcc258.BncWords
public import CriticalCollapse.Proofs.Gcc258.BncNull

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique CentreExt Bnc238 Bnc255

/--: an explicit common K_L^(3) after the source
2³ and 2⁴ coordinate factors. The maximum is bounded by the larger
factor 16 times the scalar radial control. -/
def bncKL3 (M A2 A3 : ℝ) : ℝ :=
  16*(2*(bncTimeConstant M*A3+bncRadialConstant M*(1+A2)))

/-- Graph node BNC09-01S(c): the source
radial/time bounds give every actual null-coordinate top derivative,
including the closed centre triangle and its two null edges. The common
constant is selected from M,A2,A3 before the interval and solution. -/
theorem bnc0901S_null_uniformData {Λ A2 A3 t₀ δ : ℝ}
    (hΛ : Λ < 0) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' (4*(1+|Λ|+A2^2))) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hn2 : fC2Norm t₀ δ F ≤ A2) (hn3 : fC3Norm t₀ δ F ≤ A3)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    let K := bncKL3 (4*(1+|Λ|+A2^2)) A2 A3
    (∀ d : Fin 3 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun b g => pd (centreTriangle t₀ (t₀+δ)) b g)
        (toNullField X.2.2)) p| ≤ K) ∧
    (∀ d : Fin 3 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun b g => pd (centreTriangle t₀ (t₀+δ)) b g)
        (toNullField X.2.1)) p| ≤ K) ∧
    (∀ d : Fin 4 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun b g => pd (centreTriangle t₀ (t₀+δ)) b g)
        (toNullField X.1)) p| ≤ K) := by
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
    bnc0901S_uniformData hΛ hA2 hA3 hδ hδ14 hF hn2 hn3 hX
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have sf := bnc0901S_thirdWords hu hcl cf br
    (fun p hp a b => (tf p hp a b).trans hTB)
  have sw := bnc0901S_thirdWords hu hcl cw
    (fun p hp => ((le_add_of_nonneg_right (abs_nonneg _)).trans (bm p hp)).trans hMB)
    (fun p hp a b => ((le_add_of_nonneg_right (abs_nonneg _)).trans (tm p hp a b true)).trans hTB)
  have sr := bnc0901S_fourthWords hu hcl cr
    (fun p hp => ((le_add_of_nonneg_left (abs_nonneg _)).trans (bm p hp)).trans hMB)
    (fun p hp a b c => ((le_add_of_nonneg_left (abs_nonneg _)).trans (tm p hp a b c)).trans hTB)
  have word3 (f : ℝ × ℝ → ℝ)
      (hf : ∀ p ∈ deltaJ t₀ δ, ∀ a b c : Bool, |pd (deltaJ t₀ δ) a
        (pd (deltaJ t₀ δ) b (pd (deltaJ t₀ δ) c f)) p| ≤ B) :
      ∀ d : Fin 3 → Bool, ∀ p ∈ deltaJ t₀ δ,
        |((List.ofFn d).foldr (fun b g => pd (deltaJ t₀ δ) b g) f) p| ≤ B := by
    intro d p hp
    have he : List.ofFn d = [d 0,d 1,d 2] := by simp [List.ofFn_succ]
    simpa only [he,List.foldr_cons,List.foldr_nil] using hf p hp (d 0) (d 1) (d 2)
  have word4 : ∀ d : Fin 4 → Bool, ∀ p ∈ deltaJ t₀ δ,
        |((List.ofFn d).foldr (fun b g => pd (deltaJ t₀ δ) b g) X.1) p| ≤ B := by
    intro d p hp
    have he : List.ofFn d = [d 0,d 1,d 2,d 3] := by simp [List.ofFn_succ]
    simpa only [he,List.foldr_cons,List.foldr_nil] using sr p hp (d 0) (d 1) (d 2) (d 3)
  have nf := bnc0901S_null_word_bound hδ hB 3 cf (word3 X.2.2 sf)
  have nw := bnc0901S_null_word_bound hδ hB 3 cw (word3 X.2.1 sw)
  have nr := bnc0901S_null_word_bound hδ hB 4 cr word4
  change (∀ d : Fin 3 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ), _ ≤ 16*B) ∧
    (∀ d : Fin 3 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ), _ ≤ 16*B) ∧
    (∀ d : Fin 4 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ), _ ≤ 16*B)
  refine ⟨?_,?_,?_⟩
  · intro d p hp
    have H := nf d p hp
    rw [show (2:ℝ)^3 = 8 by norm_num] at H
    linarith
  · intro d p hp
    have H := nw d p hp
    rw [show (2:ℝ)^3 = 8 by norm_num] at H
    linarith
  · intro d p hp
    simpa only [show (2:ℝ)^4 = 16 by norm_num] using nr d p hp

/-- Graph node BNC09-01S(c): the
explicit uniform K_L^(3) for the actual logarithmic datum on every
admissible triangle in the source's small parameter range. -/
theorem bnc0901S_null_smallParameters {c Λ εa εb ε uIn t₀ δ : ℝ}
    (hc : 0 ≤ c) (hΛ : Λ < 0) (hεa : 0 < εa) (hε : ε ∈ Icc εa εb)
    (hεb : εb ≤ 1) (huIn : |uIn| < 1)
    (hδ : 0 < δ) (ht₀ : uIn ≤ t₀) (htop : t₀+δ ≤ Elem.uEps ε/2)
    (hwidth : δ ≤ bncLeftWidth c Λ uIn εa εb)
    {X : Triple} (hX : X ∈ classUJ Λ (bncCentreDatum c ε) t₀ δ) :
    let K := bncKL3 (bncFamilyRadius c Λ εa) (bncA2 c εa) (bncA3 c εa)
    (∀ d : Fin 3 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun b g => pd (centreTriangle t₀ (t₀+δ)) b g)
        (toNullField X.2.2)) p| ≤ K) ∧
    (∀ d : Fin 3 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun b g => pd (centreTriangle t₀ (t₀+δ)) b g)
        (toNullField X.2.1)) p| ≤ K) ∧
    (∀ d : Fin 4 → Bool, ∀ p ∈ centreTriangle t₀ (t₀+δ),
      |((List.ofFn d).foldr (fun b g => pd (centreTriangle t₀ (t₀+δ)) b g)
        (toNullField X.1)) p| ≤ K) := by
  obtain ⟨hF,hn2,hn3⟩ := bnc0901S_datumBounds_smallParameters hc hεa hε.1
    (hε.2.trans hεb) huIn hδ ht₀ htop
  have hA2 : 0 ≤ bncA2 c εa := (fC2Norm_nonneg t₀ δ (bncCentreDatum c ε)).trans hn2
  have hA3 : 0 ≤ bncA3 c εa := (show 0 ≤ fC3Norm t₀ δ (bncCentreDatum c ε) from ENNReal.toReal_nonneg).trans hn3
  exact bnc0901S_null_uniformData hΛ hA2 hA3 hδ (hwidth.trans (min_le_left _ _)) hF hn2 hn3 hX

end CriticalCollapse.Gcc258
