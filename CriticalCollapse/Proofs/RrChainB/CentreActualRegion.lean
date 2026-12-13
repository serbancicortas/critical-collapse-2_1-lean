module

public import CriticalCollapse.Proofs.RrChainB.RegionCentre

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem Ri211 RiEps DoubleNull

/-- Graph node RR-63-DC2-J (RR-63D-C2 §2.1–2.2, Remark 2.2):
for the actual epsilon region and the background on the source z-1
region, all centre jets and C3 cancellation follow from the two source
solutions and their complete centre data. The cutoffs precede epsilon
and the cone. Common-domain restriction and the entire closed-centre
tube are derived in the proof. The theorem assumes the existence of the epsilon
source solution. -/
theorem rr63Dc2J_actualRegion {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ epsB > 0, ∀ c uIn eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min epsB (eps1 uIn)) →
      ∀ O r phi OE rE phiE : ℝ × ℝ → ℝ,
      let D0 := regionK (c^2) (curveCoeffEps c Λ 0/4) uIn
      let D := regionIEps uIn (uEps eps) c Λ eps
      IsDoubleNullSolution 3 Λ D0 O r phi →
      HasCenterData D0 (fun s => -c*Real.log (-s)) O r phi →
      IsDoubleNullSolution 3 Λ D OE rE phiE →
      HasCenterData D (fun s => -((1-eps)*c)*Real.log (-s)) OE rE phiE →
      ContDiffOn ℝ 3 (scalarDifference phi phiE eps) D ∧
      ∀ s ∈ Icc uIn (uEps eps),
        let g := fun t => phiE (t,t)
        let g2 := derivWithin (derivWithin g (Icc uIn (uEps eps)))
          (Icc uIn (uEps eps)) s
        partialU D rE (s,s) = -1/2 ∧
        partialU D (partialV D rE) (s,s) = 0 ∧
        partialV D (partialV D rE) (s,s) = 0 ∧
        partialU D (partialU D rE) (s,s) = 0 ∧
        partialU D phiE (s,s) = partialV D phiE (s,s) ∧
        partialU D (partialV D phiE) (s,s) = g2/8 ∧
        partialV D (partialV D phiE) (s,s) = 3*g2/8 ∧
        partialU D (partialU D phiE) (s,s) = 3*g2/8 ∧
        ∀ i j : ℕ, i+j ≤ 3 →
          (partialU D)^[i] ((partialV D)^[j] (scalarDifference phi phiE eps)) (s,s) = 0 := by
  obtain ⟨U,hU,hU1,HU⟩ := rr63Dc2J_uniformTube hn hΛ
  let epsB := min (1/16 : ℝ) (1/(16*(1+|Real.log (|Λ|)/Real.log 4|)))
  have heB : 0 < epsB := lt_min (by norm_num) (by positivity)
  refine ⟨U,hU,epsB,heB,?_⟩
  intro c uIn eps hc hu he O r phi OE rE phiE D0 D hs hd hsE hdE
  have he1 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le.trans (min_le_left _ _)
  have hecut : eps ≤ 1/(16*(1+|Real.log (|Λ|)/Real.log 4|)) :=
    (he.2.trans_le (min_le_left _ _)).le.trans (min_le_right _ _)
  obtain ⟨hce,hua,hh,htube⟩ := HU c eps uIn hc he.1 he1 hu
    (he.2.trans_le (min_le_right _ _))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc0 : (7/8 : ℝ) ≤ c^2 := by
    rw [hc,le_div_iff₀ (by positivity)]
    linarith only [hnR]
  have hc1 : c^2 < 1 := by
    rw [hc,div_lt_iff₀ (by positivity)]
    linarith
  have hu1 : -1 ≤ uIn := by linarith [hu.1,hU1]
  have hsub : D ⊆ D0 :=
    RrChainA.rrP_enlargedRegionInclusion hΛ hc0 hc1 he.1 he1 hu1 hecut
  have hsD := Model2.isDoubleNullSolution_mono hs hsub hsE.2.1
  have hs2 : IsDoubleNullSolution 2 Λ D0 O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),
      hs.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hdD := LocRi191.hasCenterData_restrict hs2 hd hsub hsE.2.1
  exact rr63Dc2J_onSourceTube hsD hsE hdD hdE hua (uEps_neg he.1) hh htube

end CriticalCollapse.RrChainB
