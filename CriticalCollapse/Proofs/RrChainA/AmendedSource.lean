module

public import CriticalCollapse.Proofs.RrChainA.AmendedRadius
public import CriticalCollapse.Proofs.RrChainA.AmendedBackground

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData MiscBGB

/-- Graph node R63B-5(c), actual source-family reduction under
(RR-63B-STEPS L182): the proved U9-BG background and the epsilon
solution's sharp first-derivative interval imply the full amended radius
comparison. Cutoffs precede the family. This analytic export leaves the
epsilon existence/derivative proof to R63B-3; the derivative premise is
not asserted to be that predecessor's full source conclusion. -/
theorem r63b5_amendedClauseC_actual_of_dv {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ epsP4 > 0, epsP4 ≤ 1/16 ∧
      ∀ eps uIn : ℝ, 0 < eps → eps ≤ epsP4 → uIn < 0 → |uIn| ≤ U →
      ∀ ΩE rE φE : ℝ × ℝ → ℝ,
        let G := regionIEps uIn (uEps eps) (b0c n) Λ eps
        IsDoubleNullSolution 2 Λ G ΩE rE φE →
        HasCenterData G (phiCenterLog (cEps (b0c n) eps)) ΩE rE φE →
        (∀ q ∈ G, (1/3 : ℝ) ≤ partialV G rE q ∧ partialV G rE q ≤ 3/4) →
        ∀ p ∈ G,
          (p.2-p.1)/4 ≤ rE p ∧ rE p ≤ 3*(p.2-p.1)/4 ∧
          bgSourceRadius hn hΛ uIn p/3 ≤ rE p ∧
          rE p ≤ 3*bgSourceRadius hn hΛ uIn p ∧
          (p.1 < p.2 → 0 < bgSourceRadius hn hΛ uIn p ∧ 0 < rE p ∧
            (4/9 : ℝ) ≤ rE p/bgSourceRadius hn hΛ uIn p ∧
            rE p/bgSourceRadius hn hΛ uIn p ≤ 9/4 ∧
            (1/3 : ℝ) ≤ rE p/bgSourceRadius hn hΛ uIn p ∧
            rE p/bgSourceRadius hn hΛ uIn p ≤ 3) := by
  obtain ⟨U,hU,hU1,hUB,e,he,he16,H⟩ := r63b5_backgroundGap hn hΛ
  refine ⟨U,hU,hU1,hUB,e,he,he16,?_⟩
  intro eps uIn heps hecut huIn hcut ΩE rE φE G hs hd hdv p hp
  have hc : (p.1,p.1) ∈ G := r63b5_outgoingSegment hp p.1 ⟨le_rfl,hp.2.2.1⟩
  have hzero : rE (p.1,p.1) = 0 := (hd.1 _ hc).2.mpr rfl
  exact r63b5_amendedClauseC_of_dv hp
    (hs.2.2.2.1.differentiableOn (by norm_num)) hzero hdv
    (H eps uIn heps hecut huIn hcut p hp)

end CriticalCollapse.RrChainA
