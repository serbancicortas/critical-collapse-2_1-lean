module

public import CriticalCollapse.Proofs.BnChainB.EarlyRadiusWeights
public import CriticalCollapse.Proofs.Gt36.BondiTopology

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 BnChainA Elem Geom NCData Rrx294

/-- Graph node BNCD-W (BNCD-CLOSE §3.1 W1/W2).
The upper radius bound at the left edge of the second strip bounds the
radius on both earlier pieces. The comparison is on a single outgoing
ray of the retained polygon, whose radius is increasing by BNCD-R. -/
theorem bncdW_early_radius_from_second_strip {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ}
    (hΛ : Λ < 0) :
    ∃ U > 0, ∀ {uIn vStar ε cut M : ℝ},
      uIn ∈ Ico (-U) 0 → vStar < 0 → 0 < ε → ε ≤ 1/16 →
      uEps ε ≤ vStar → 0 ≤ cut →
      let t := uEps ε
      let H := bnc01CommonCoordinate n vStar
      let P := kM uIn t (H cut)
      let Q := Icc uIn t ×ˢ Icc (H (epsilonVSeam n (b0c n) Λ ε)) (H 0)
      ∀ {r : ℝ × ℝ → ℝ}, DifferentiableOn ℝ r P →
      (∀ p ∈ P, 0 < partialV P r p) →
      (∀ p ∈ Q, r p ≤ M) →
      ∀ p ∈ regionIEps uIn t (b0c n) Λ ε ∪ RrChainC.firstStrip (b0c n) Λ uIn ε,
        r (p.1,H (b0Vchart n p.2)) ≤ M := by
  obtain ⟨U₁,hU₁,hMap⟩ := bncdW_early_pieces_in_common_polygon hn hΛ
  obtain ⟨U₂,hU₂,hCover⟩ := EpsChainB.firstStrip_compactPastCover hΛ
  refine ⟨min U₁ U₂,lt_min hU₁ hU₂,?_⟩
  intro uIn vStar ε cut M hu hStar he heMax htStar hCut t H P Q r hReg hSlope hBound p hp
  have hu₁ : uIn ∈ Ico (-U₁) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have hn₁ : 1 ≤ n := by omega
  let b := epsilonSeam (b0c n) Λ ε
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hg := (rrP_parameterShifts hc₀ hc₁ he.le heMax).2.2.2.1
  have hUnion := (hCover (b0c n) ε he hg.le uIn hu₂ b le_rfl).1
  have hp' : p ∈ kM uIn t b := hUnion ▸ hp
  have hcε : cEps (b0c n) ε ≠ 0 :=
    sq_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans hg)
  have hb : b < 0 := vCurveEps_neg _ _ _ _ hΛ hcε (uEps_neg he)
  have hV : b0Vchart n p.2 ≤ epsilonVSeam n (b0c n) Λ ε :=
    (b0Vchart_le_iff hn₁ (hp'.2.2.2.trans_lt hb) hb).2 hp'.2.2.2
  have hpP : (p.1,H (b0Vchart n p.2)) ∈ P :=
    hMap hu₁ hStar he heMax htStar hCut hp
  have hm := (bnc01_common_smooth hn₁ hStar).2.1.monotone
  have hy := hm hV
  have hz : H (epsilonVSeam n (b0c n) Λ ε) ≤ H 0 :=
    hm (b0Vchart_neg (n := n) hb).le
  have hRight : (p.1,H (epsilonVSeam n (b0c n) Λ ε)) ∈ P :=
    ⟨hpP.1,hpP.2.1,hpP.2.2.1.trans hy,hz.trans (hm hCut)⟩
  have hSections (u : ℝ) : Set.OrdConnected {x : ℝ | (u,x) ∈ P} := by
    refine ⟨?_⟩
    intro a ha b hb x hx
    exact ⟨ha.1,ha.2.1,ha.2.2.1.trans hx.1,hx.2.trans hb.2.2.2⟩
  exact ((Gt36.gt36_slice_strictMono hSections hReg hSlope p.1).monotoneOn hpP hRight hy).trans
    (hBound _ ⟨⟨hpP.1,hpP.2.1⟩,le_rfl,hz⟩)

end CriticalCollapse.BnChainB
