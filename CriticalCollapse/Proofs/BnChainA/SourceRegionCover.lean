module

public import CriticalCollapse.Proofs.BnChainA.SourceChartContinuation
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0 Elem NCData Rrx294 RrChainA GammaCe BnChainB Geom

/-- Graph nodes BNASM-B2 and BNASM-C0, actual separating-curve order
(source L.2385–2390). The native v-curve is
increasing for negative u, and its physical V-image stays below the seam.
The coordinate is V(v), with the polynomial inverse used only in the
opposite direction. -/
theorem bnasm_source_curve_order {n : ℕ} (hn : 1 ≤ n)
    {c Λ ε u a : ℝ} (hΛ : Λ < 0) (hc : cEps c ε ≠ 0)
    (hua : u ≤ a) (ha : a < 0) :
    vCurveEps c Λ ε u ≤ vCurveEps c Λ ε a ∧
    b0Vchart n (vCurveEps c Λ ε u) ≤ b0Vchart n (vCurveEps c Λ ε a) ∧
    b0Vchart n (vCurveEps c Λ ε a) < 0 := by
  have hu : u < 0 := hua.trans_lt ha
  have huC := vCurveEps_neg c Λ ε u hΛ hc hu
  have haC := vCurveEps_neg c Λ ε a hΛ hc ha
  have hAbs : |a| ≤ |u| := by
    rw [abs_of_neg ha,abs_of_neg hu]
    linarith
  have hK : 0 ≤ curveCoeffEps c Λ ε := by
    unfold curveCoeffEps
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hCurve : vCurveEps c Λ ε u ≤ vCurveEps c Λ ε a := by
    rw [rrP_curveFormula hc,rrP_curveFormula hc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hAbs (by positivity)) hK)
  exact ⟨hCurve,(b0Vchart_le_iff hn huC haC).mpr hCurve,b0Vchart_neg haC⟩

/-- Graph node BNASM-B2, the actual four source pieces
. Every old-V point of the retained polygon
belongs to Region I, the first strip, the second strip, or the exterior.
Both negative-chart pieces lie in the closed negative interval ending at
the actual seam. This proves the cover rather than assuming a set cover.
The exterior conclusion retains the caller's full natural endpoint. -/
theorem bnasmB2_actual_source_cover {n : ℕ} (hn : 1 ≤ n)
    {c Λ ε uIn B : ℝ} (hΛ : Λ < 0) (hc : cEps c ε ≠ 0) (hε : 0 < ε) :
    let a := uEps ε
    let A := b0VGamma n uIn
    let M := epsilonVSeam n c Λ ε
    ∀ p ∈ bndRetainedOldV n uIn a B,
      ((p.1,inverseOutgoingChart n p.2) ∈ regionIEps uIn a c Λ ε ∧
        p.2 ∈ Icc A M) ∨
      (b0Vchart n (vCurveEps c Λ ε p.1) ≤ p.2 ∧ p.2 ∈ Icc A M) ∨
      p.2 ∈ Icc M 0 ∨ p.2 ∈ Icc 0 B := by
  intro a A M p hp
  have ha : a < 0 := uEps_neg hε
  have hu : p.1 < 0 := hp.2.1.trans_lt ha
  have huIn : uIn < 0 := hp.1.trans_lt hu
  have hLower : A ≤ p.2 :=
    ((b0Vchart_le_iff hn huIn hu).mpr hp.1).trans hp.2.2.1
  have hCurve := bnasm_source_curve_order hn hΛ hc hp.2.1 ha
  have hM : b0Vchart n (vCurveEps c Λ ε a)=M := rfl
  rw [hM] at hCurve
  by_cases hI : p.2 ≤ b0Vchart n (vCurveEps c Λ ε p.1)
  · left
    have hvC : vCurveEps c Λ ε p.1 < 0 :=
      vCurveEps_neg c Λ ε p.1 hΛ hc hu
    have hV : p.2 < 0 := hI.trans_lt (b0Vchart_neg hvC)
    have hv : inverseOutgoingChart n p.2 < 0 := by
      rw [inverseOutgoingChart_eq_b0vOfV]
      exact b0vOfV_neg hV
    have hInv : b0Vchart n (inverseOutgoingChart n p.2)=p.2 := by
      rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hV]
    refine ⟨⟨hp.1,hp.2.1,?_,?_⟩,hLower,hI.trans hCurve.2.1⟩
    · exact (b0Vchart_le_iff hn hu hv).mp (by rw [hInv]; exact hp.2.2.1)
    · exact (b0Vchart_le_iff hn hv hvC).mp (by rwa [hInv])
  by_cases hS : p.2 ≤ M
  · exact Or.inr (Or.inl ⟨le_of_not_ge hI,hLower,hS⟩)
  by_cases h₂ : p.2 ≤ 0
  · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_ge hS,h₂⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨le_of_not_ge h₂,hp.2.2.2⟩))

/-- Graph nodes BNASM-B2 and BNASM-C0, inverse common-chart geometry
. Every point of the
common polygon has a unique old-V representative in the actual retained
source region. No solution or full-domain existence premise is needed. -/
theorem bnasm_common_point_source {n : ℕ} (hn : 1 ≤ n)
    {uIn a vStar B : ℝ} (hua : uIn < a) (ha : a ≤ vStar)
    (hStar : vStar < 0) (hB : 0 ≤ B) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) B
    let F := Function.invFunOn H J
    ∀ p ∈ kM uIn a (H B),
      (p.1,F p.2) ∈ bndRetainedOldV n uIn a B ∧
      H (F p.2)=p.2 := by
  intro H J F p hp
  have hIn : uIn < 0 := (hua.le.trans ha).trans_lt hStar
  have hAB : b0VGamma n uIn < B := (b0Vchart_neg hIn).trans_le hB
  have hd := (bnc01_common_compact_charts hn hStar hAB).1
  have hA : H (b0VGamma n uIn)=uIn := bnc01_common_centre hn hStar (hua.le.trans ha)
  have hpJ : p.2 ∈ Icc (H (b0VGamma n uIn)) (H B) := by
    rw [hA]
    exact ⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩
  have hF : F p.2 ∈ J := hd.mapsTo_inv hpJ
  have hEq : H (F p.2)=p.2 := hd.rightInvOn hpJ
  have hMono : StrictMono H := (bnc01_common_smooth hn hStar).2.1
  refine ⟨⟨hp.1,hp.2.1,?_,hF.2⟩,hEq⟩
  apply hMono.le_iff_le.mp
  change H (b0VGamma n p.1) ≤ H (F p.2)
  have hCentre : H (b0VGamma n p.1)=p.1 :=
    bnc01_common_centre hn hStar (hp.2.1.trans ha)
  rw [hEq,hCentre]
  exact hp.2.2.1

end CriticalCollapse.BnChainA
