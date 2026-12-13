module

public import CriticalCollapse.Proofs.GtCt14d.JetBounds

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b Flat

/-- Graph node GT-CT-14 (proof L.368): linearity of the free solution on the data interval. -/
theorem centreA_sub {t₀ δ : ℝ} {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc t₀ (t₀ + δ))) (hG : ContinuousOn G (Icc t₀ (t₀ + δ))) :
    EqOn (fun q => centreA F q - centreA G q) (centreA (fun t => F t - G t)) (deltaJ t₀ δ) := by
  intro p hp
  have ca : Continuous (fun θ : ℝ => p.2 + p.1 * Real.sin θ) := by fun_prop
  have hrange : ∀ θ : ℝ, p.2 + p.1 * Real.sin θ ∈ Icc t₀ (t₀ + δ) := fun θ =>
    flACm3_argument_mem hp ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
  have cF : ContinuousOn (fun θ : ℝ => F (p.2 + p.1 * Real.sin θ))
      (uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
    hF.comp ca.continuousOn (fun θ _ => hrange θ)
  have cG : ContinuousOn (fun θ : ℝ => G (p.2 + p.1 * Real.sin θ))
      (uIcc (-(Real.pi / 2)) (Real.pi / 2)) :=
    hG.comp ca.continuousOn (fun θ _ => hrange θ)
  change flatA F p.2 p.1 - flatA G p.2 p.1 = flatA (fun t => F t - G t) p.2 p.1
  simp only [flatA_eq_theta, one_mul]
  rw [← mul_sub, ← intervalIntegral.integral_sub cF.intervalIntegrable cG.intervalIntegrable]

/-- Graph node GT-CT-14 (proof L.368): FL-A bounds the full second jet of the difference
of free solutions by the within-interval C² norm of the difference of the data. -/
theorem centreA_difference_jetDist {t₀ δ : ℝ} (hδ : 0 < δ) {F G : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ))) :
    JetDist 2 (deltaJ t₀ δ) (centreA F) (centreA G) (fC2Norm t₀ δ (fun t => F t - G t)) := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hD := hF.sub hG
  have hb : JetDist 2 (deltaJ t₀ δ) (centreA (fun t => F t - G t)) (fun _ => 0)
      (fC2Norm t₀ δ (fun t => F t - G t)) :=
    jetBound_two (fun p hp => centreA_word_le hδ hD [] (by simp) hp)
      (fun p hp d => centreA_pd_le hδ hD d hp)
      (fun p hp a b => centreA_pd2_le hδ hD a b hp)
  exact jetDist_of_sub hu (centreA_props hδ hF).1 (centreA_props hδ hG).1
    (hb.congr (fun p hp => (centreA_sub hF.continuousOn hG.continuousOn hp).symm) (fun _ _ => rfl))

end CriticalCollapse.GtCt14
