module

public import CriticalCollapse.Proofs.BnChainB.EarlyCurveTime
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 BnChainA Elem Geom NCData Rrx294 RrChainC

/-- Graph node BNCD-W (BNCD-CLOSE §3.1 W1/W2 and §3.2).
The two early paper pieces map into the retained common polygon.
The centre identity and the negative matching cap apply at the closed seams. -/
theorem bncdW_early_pieces_in_common_polygon {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ}
    (hΛ : Λ < 0) :
    ∃ U > 0, ∀ {uIn vStar ε cut : ℝ},
      uIn ∈ Ico (-U) 0 → vStar < 0 → 0 < ε → ε ≤ 1/16 →
      uEps ε ≤ vStar → 0 ≤ cut →
      let H := bnc01CommonCoordinate n vStar
      MapsTo (fun p : ℝ × ℝ => (p.1, H (b0Vchart n p.2)))
        (regionIEps uIn (uEps ε) (b0c n) Λ ε ∪ firstStrip (b0c n) Λ uIn ε)
        (kM uIn (uEps ε) (H cut)) := by
  obtain ⟨U,hU,hCover⟩ := EpsChainB.firstStrip_compactPastCover hΛ
  refine ⟨U,hU,?_⟩
  intro uIn vStar ε cut huIn hvStar hε hεMax hEarly hCut H p hp
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hg : 3 / 4 ≤ (cEps (b0c n) ε)^2 :=
    (rrP_parameterShifts hc₀ hc₁ hε.le hεMax).2.2.2.1.le
  let b := epsilonSeam (b0c n) Λ ε
  have hUnion : regionIEps uIn (uEps ε) (b0c n) Λ ε ∪ firstStrip (b0c n) Λ uIn ε =
      kM uIn (uEps ε) b :=
    (hCover (b0c n) ε hε hg uIn huIn b le_rfl).1
  have hp' : p ∈ kM uIn (uEps ε) b := hUnion ▸ hp
  obtain ⟨hu,ht,huv,hvb⟩ := hp'
  have hcε : cEps (b0c n) ε ≠ 0 :=
    sq_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans_le hg)
  have hb : b < 0 := vCurveEps_neg _ _ _ _ hΛ hcε (uEps_neg hε)
  have hv : p.2 < 0 := hvb.trans_lt hb
  have hn₁ : 1 ≤ n := by omega
  have hMono := (bnc01_common_smooth hn₁ hvStar).2.1.monotone
  have hlower := hMono ((b0Vchart_le_iff hn₁ (huv.trans_lt hv) hv).2 huv)
  rw [show b0Vchart n p.1 = b0VGamma n p.1 from rfl,
    bnc01_common_centre hn₁ hvStar (ht.trans hEarly)] at hlower
  have hUpper := hMono ((b0Vchart_neg (n := n) hv).le.trans hCut)
  exact ⟨hu, ht, hlower, hUpper⟩

/-- Graph node BNCD-W (BNCD-CLOSE §3.1 W1/W2). This estimate converts a pointwise
upper radius bound into a weight bound. Negative exponents use the
full compact-parameter Lemma R on the same common polygon, retaining
its explicit off-centre factor. -/
theorem bncdW_early_weight_with_radius_of_inputs {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ}
    (hΛ : Λ < 0) :
    ∃ U > 0, ∀ {uIn vStar εa εb A : ℝ}, uIn ∈ Ico (-U) 0 → vStar < 0 →
    0 < εa → εb ≤ 1/16 →
    ∀ (cut : ℝ → ℝ) (r : ℝ → ℝ × ℝ → ℝ),
    (∀ ε ∈ Icc εa εb, uEps ε ≤ vStar ∧ 0 ≤ cut ε) →
    let H := bnc01CommonCoordinate n vStar
    let F := fun p : ℝ × ℝ => (p.1, H (b0Vchart n p.2))
    (∃ m > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ kM uIn (uEps ε) (H (cut ε)),
      m ≤ partialV (kM uIn (uEps ε) (H (cut ε))) (r ε) p ∧
      m * (p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m * δ ≤ r ε p) →
    ∀ a b c d e : ℝ, ∃ m > 0, ∃ C > 0, ∀ ε ∈ Icc εa εb,
    ∀ p ∈ regionIEps uIn (uEps ε) (b0c n) Λ ε ∪ firstStrip (b0c n) Λ uIn ε,
      let w := |p.1|^a * |p.2|^b * |coordV n p.2|^c *
        |inverseEpsilonCurve (b0c n) Λ ε p.2|^d * (r ε (F p))^e
      (0 ≤ e → r ε (F p) ≤ A * |uIn| → w ≤ C) ∧
      (e < 0 → ∀ δ > 0, δ ≤ (F p).2 - p.1 → w ≤ C * (m * δ)^e) := by
  obtain ⟨U,hU,cover⟩ := bncdW_early_pieces_in_common_polygon hn hΛ
  refine ⟨U,hU,?_⟩
  intro uIn vStar εa εb A huIn hvStar ha hb cut r hCut H F hBncdR a b c d e
  obtain ⟨m,hm,hR⟩ := hBncdR
  obtain ⟨C,hC,hW⟩ := bncdW_early_coordinate_monomials (n := n) (uIn := uIn)
    hΛ (b0Par_c_pos n hn).ne' ha (hb.trans_lt (by norm_num)) a b c d
  let B := max 1 (A * |uIn|)
  refine ⟨m,hm,max C (C * B^e),hC.trans_le (le_max_left _ _),?_⟩
  intro ε he p hp w
  obtain ⟨hEarly,hNonneg⟩ := hCut ε he
  have hpK : F p ∈ kM uIn (uEps ε) (H (cut ε)) :=
    cover huIn hvStar (ha.trans_le he.1) (he.2.trans hb) hEarly hNonneg hp
  have hGap : 0 ≤ (F p).2 - p.1 := sub_nonneg.mpr hpK.2.2.1
  obtain ⟨_,hLower,hOff⟩ := hR ε he (F p) hpK
  have hNonnegR := (mul_nonneg hm.le hGap).trans hLower
  have hWeight := hW ε he p hp
  constructor
  · intro he₀ hUpper
    have hRadius : r ε (F p) ≤ B := hUpper.trans (le_max_right _ _)
    exact (mul_le_mul hWeight (Real.rpow_le_rpow hNonnegR hRadius he₀)
      (Real.rpow_nonneg hNonnegR _) hC.le).trans (le_max_right _ _)
  · intro he₀ δ hδ hDistance
    have hδ₀ : 0 < m * δ := mul_pos hm hδ
    have hNeg := Real.rpow_le_rpow_of_nonpos hδ₀ (hOff δ hδ hDistance) he₀.le
    exact mul_le_mul (hWeight.trans (le_max_left _ _)) hNeg
      (Real.rpow_nonneg hNonnegR _) (hC.le.trans (le_max_left _ _))

end CriticalCollapse.BnChainB
