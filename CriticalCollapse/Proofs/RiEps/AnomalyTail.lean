module

public import CriticalCollapse.Proofs.RiEps.AnomalySource
public import CriticalCollapse.Proofs.Model2.Restrict

/- Proof adapted from the office Eps290 development, read-only. -/
@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull Riabc272 Ri211

/-- Graph node RIE-A3: third outgoing
derivatives of the actual logarithmic radius derivative are unchanged by
restriction to a domain with unique within-domain derivatives. -/
theorem logRadiusThird_restrict {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r D) (hp : ∀ p ∈ D, 0 < partialV D r p) :
    EqOn (partialV Q (partialV Q (partialV Q (fun p => Real.log (partialV Q r p)))))
      (partialV D (partialV D (partialV D (fun p => Real.log (partialV D r p))))) Q := by
  have hrD : ContDiffOn ℝ 3 (partialV D r) D :=
    contDiffOn_partialV (n := 3) hr hD
  have hL : ContDiffOn ℝ 3 (fun p => Real.log (partialV D r p)) D :=
    hrD.log (fun p h => (hp p h).ne')
  have hL1 : ContDiffOn ℝ 2 (partialV D (fun p => Real.log (partialV D r p))) D :=
    contDiffOn_partialV (n := 2) hL hD
  have hL2 : ContDiffOn ℝ 1 (partialV D (partialV D (fun p => Real.log (partialV D r p)))) D :=
    contDiffOn_partialV (n := 1) hL1 hD
  have e0 : EqOn (fun p => Real.log (partialV Q r p)) (fun p => Real.log (partialV D r p)) Q := by
    intro p hpQ
    dsimp only
    rw [Model2.partialV_subset hQD hQ hpQ (hr.differentiableOn (by norm_num) p (hQD hpQ))]
  have e1 : EqOn (partialV Q (fun p => Real.log (partialV Q r p)))
      (partialV D (fun p => Real.log (partialV D r p))) Q := by
    intro p hpQ
    rw [partialV_congr e0 hpQ]
    exact Model2.partialV_subset hQD hQ hpQ (hL.differentiableOn (by norm_num) p (hQD hpQ))
  have e2 : EqOn (partialV Q (partialV Q (fun p => Real.log (partialV Q r p))))
      (partialV D (partialV D (fun p => Real.log (partialV D r p)))) Q := by
    intro p hpQ
    rw [partialV_congr e1 hpQ]
    exact Model2.partialV_subset hQD hQ hpQ (hL1.differentiableOn (by norm_num) p (hQD hpQ))
  intro p hpQ
  rw [partialV_congr e2 hpQ]
  exact Model2.partialV_subset hQD hQ hpQ (hL2.differentiableOn (by norm_num) p (hQD hpQ))

/-- Graph node RIE-A3: tail restriction moves
the fourth-radius cutoff from the original background vertex to the chosen
cone vertex. The background need not itself start inside the new cutoff.
Smooth background fields and positive outgoing radius derivative are the
node's source Region I hypotheses. All derivatives remain in the original
background domain. The cutoff and constant precede the background. -/
theorem rieA3_on_backgroundTail (Lambda : ℝ) (hLambda : Lambda < 0) (c : ℝ)
    (hc0 : 3 / 4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ U > 0, ∃ C > 0, ∀ uIn < (0 : ℝ), ∀ O r phi : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Lambda (regionI c Lambda uIn) O r phi) →
      HasCenterData (regionI c Lambda uIn) (phiCenterLog c) O r phi →
      (∀ p ∈ regionI c Lambda uIn, 0 < partialV (regionI c Lambda uIn) r p) →
      ∀ a ∈ Ico uIn 0, -U ≤ a → ∀ eps ∈ Icc (0 : ℝ) 1,
      ∀ v, (a,v) ∈ regionI c Lambda uIn →
      let D := regionI c Lambda uIn
      eps * (2-eps) * |partialV D (partialV D (partialV D (fun p => Real.log (partialV D r p)))) (a,v)| ≤
        C * eps * |a|^(c^2+2) * |v|^(-c^2-3) ∧
      eps * (2-eps) * |partialV D (partialV D (partialV D (fun p => Real.log (partialV D r p)))) (a,v)| ≤
        C * eps * |v|^(-3 : ℝ) := by
  obtain ⟨U, hU, C, hC, H⟩ := rieA3 Lambda hLambda c hc0 hc1
  let K := (4 : ℝ)^zC c * |Lambda|^(1/c^2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  let UB := bootstrapThreshold Lambda (c^2) K
  have hUB : 0 < UB := riaBc_threshold_positive hLambda hc0 hc1 hK
  refine ⟨min U UB, lt_min hU hUB, C, hC, ?_⟩
  intro uIn huIn O r phi hs hd hpos a ha hacut eps heps v hv
  let D := regionI c Lambda uIn
  let Q := regionI c Lambda a
  have haU : a ∈ Ico (-U) 0 := ⟨by linarith [min_le_left U UB], ha.2⟩
  have hab : |a| ≤ UB := by rw [abs_of_neg ha.2]; linarith [min_le_right U UB]
  have hQD : Q ⊆ D := fun p hp => ⟨ha.1.trans hp.1, hp.2⟩
  have hQ : UniqueDiffOn ℝ Q := by
    rw [show Q = regionK (c^2) K a from Ria279.regionI_eq_regionK (by linarith)]
    exact riaBc_region_uniqueDiff (sq_nonneg c) hK ha.2
      (riaBc_threshold_p1 hLambda hc0 hc1 hK ha.2 hab)
  have hsQ := Model2.isDoubleNullSolution_mono (hs 2 le_rfl) hQD hQ
  have hdQ := R1fu287.hasCenterData_mono (hs 2 le_rfl) hd hQD hQ
  have hvQ : (a,v) ∈ Q := ⟨le_rfl, ha.2, hv.2.2⟩
  have hb := H a haU O r phi hsQ hdQ eps heps (a,v) hvQ
  have heq := logRadiusThird_restrict hQD (hs 2 le_rfl).2.1 hQ
    (hs 3 (by norm_num)).2.2.2.1 hpos hvQ
  dsimp only [D, Q] at heq
  dsimp only at hb ⊢
  rwa [heq] at hb

end CriticalCollapse.RiEps
