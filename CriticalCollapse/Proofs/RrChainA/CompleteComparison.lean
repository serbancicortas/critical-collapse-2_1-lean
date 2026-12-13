module

public import CriticalCollapse.Proofs.RrChainA.ComparisonAssembly

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem NCData Rrx294 GammaCe

/-- Graph node RR-65-1 (P63-65-RERUNS L404–415), analytic assembly:
all identities, outgoing comparisons, bulk reciprocal-gamma and radius
comparisons, and their background-weight versions. One coefficient precedes
c, epsilon, the cone and fields. The two background weight assumptions are
explicit analytic inputs, not the full C0 predecessor; this declaration is
an intermediate until they are obtained on the entire actual outgoing cone. -/
theorem rr651_analyticAssembly {n : ℕ} {Λ A : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hA : 1 ≤ A) :
    ∃ B > 0, ∀ c eps uIn V0 : ℝ,
    c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    0 < eps → eps ≤ 1/16 → -1 ≤ uIn → uIn ≤ uEps eps → 0 ≤ V0 →
    ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
      (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
        (epsilonVSeam n c Λ eps) V0),
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
      A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
        2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ∧
      2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ≤
        2*A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1))) →
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
      A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
        partialV E.domain E.radius (uEps eps,V) ∧
      partialV E.domain E.radius (uEps eps,V) ≤
        A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1))) →
    let a := (cEps c eps)^2
    let m := (2*(n : ℝ)-1)*(1-eps)^2
    let gEnd := fun V => E.OmegaEpsSq (uEps eps,V)/
      partialV E.domainEps E.radiusEps (uEps eps,V)
    let rVEnd := fun V => partialV E.domain E.radius (uEps eps,V)
    (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
      |uEps eps|^a/gEnd V =
        (2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/
          partialV E.domain E.radius (uEps eps,V)))^((1-eps)^2)/2 ∧
      B⁻¹*(|uEps eps|^(a+2)+|V|^m) ≤ |uEps eps|^a/gEnd V ∧
      |uEps eps|^a/gEnd V ≤ B*(|uEps eps|^(a+2)+|V|^m)) ∧
    (4*|uEps eps|^(a+2) ≤ (|uEps eps|^(c^2+2))^((1-eps)^2) ∧
      (|uEps eps|^(c^2+2))^((1-eps)^2) ≤ 16*|uEps eps|^(a+2)) ∧
    ∀ p ∈ strip2 uIn (uEps eps) (epsilonVSeam n c Λ eps),
      B⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤
        |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ∧
      |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ≤
        B*(|p.1|^(a+2)+|p.2|^m) ∧
      B⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤ stripDvRA Λ a (uEps eps) gEnd rVEnd p ∧
      stripDvRA Λ a (uEps eps) gEnd rVEnd p ≤ B*(|p.1|^(a+2)+|p.2|^m) ∧
      B⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ≤
        |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ∧
      |p.1|^a/stripGammaA Λ a (uEps eps) gEnd p ≤
        B*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ∧
      B⁻¹*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) ≤
        stripDvRA Λ a (uEps eps) gEnd rVEnd p ∧
      stripDvRA Λ a (uEps eps) gEnd rVEnd p ≤
        B*(|p.1|^(c^2+2)+|p.2|^(2*(n : ℝ)-1)) := by
  let C := 4096*A^2
  let L := min (|Λ|/12) C⁻¹
  let H := max (|Λ|/11) C
  let B := 68*(1+L⁻¹+H)*(1+C)
  have hCp : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg (A-1)]
  have hL : 0 < L := lt_min (by have := abs_pos.mpr hΛ.ne; positivity) (inv_pos.mpr hCp)
  have hH : 0 ≤ H := hCp.le.trans (le_max_right _ _)
  have hB : 0 < B := by dsimp [B]; positivity
  have hCB : C ≤ B := by
    have hHC : C ≤ H := le_max_right _ _
    have hLi : 0 < L⁻¹ := inv_pos.mpr hL
    dsimp [B]
    have hh : C ≤ (1+L⁻¹+H)*(1+C) := by nlinarith
    have hp : 0 ≤ (1+L⁻¹+H)*(1+C) := by positivity
    nlinarith
  have hBi : B⁻¹ ≤ C⁻¹ := inv_anti₀ hCp hCB
  refine ⟨B,hB,?_⟩
  intro c eps uIn V0 hc heps heps1 hu1 huEnd hV0 D E hG hR a m gEnd rVEnd
  have hcB := rrP_sourceParameterBounds hn hc
  have hOut := approximateSolutionStrip_actualOutgoingWeights (by omega : 1 ≤ n) hcB.2.le
    D E heps heps1 hV0 (rrP_actualVSeamUnit D E heps).2 hA hG hR
  have hBulk := approximateSolutionStrip_actualBulkWeights (uIn := uIn) hn hΛ hc D E heps heps1 hV0 hA hG hR
  refine ⟨?_,(rr651_cutoffFactor (c := c) heps (by linarith)).2,?_⟩
  · intro V hV
    have hId := (rr651_actualQuotients (c := c) D E heps heps1 ⟨hV.1,hV.2.trans hV0⟩).1
    have hh := hOut V hV
    have hw : 0 ≤ |uEps eps|^(a+2)+|V|^m := by positivity
    exact ⟨hId,(mul_le_mul_of_nonneg_right hBi hw).trans hh.1,
      hh.2.1.trans (mul_le_mul_of_nonneg_right hCB hw)⟩
  · intro p hp
    have hh := hBulk p hp
    have huNeg : p.1 < 0 := hp.2.1.trans_lt (uEps_neg heps)
    have hU : |p.1| ≤ 1 := by rw [abs_of_neg huNeg]; linarith [hp.1]
    have hUE : |uEps eps| ≤ |p.1| := by
      rw [abs_of_neg (uEps_neg heps),abs_of_neg huNeg]
      linarith [hp.2.1]
    have hV : |p.2| ≤ 1 := by
      rw [abs_of_nonpos hp.2.2.2]
      have hVE := (rrP_actualVSeamUnit D E heps).2
      have hleft : -(epsilonVSeam n c Λ eps) ≤ 1 := (neg_le_abs _).trans hVE
      linarith [hp.2.2.1]
    have hW := rrP_weightSums (sq_nonneg c) hcB.2.le heps heps1 hUE hU
      (abs_nonneg p.2) hV (show 0 < 2*(n : ℝ)-1 by
        have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
    have Hfull := rr651_comparisonChain hL hH hC1
      (show 0 ≤ |p.1|^(a+2)+|p.2|^m by positivity) hW.1 hW.2
      hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
    exact Hfull.2

end CriticalCollapse.RrChainA
