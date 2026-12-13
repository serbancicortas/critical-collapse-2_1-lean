module

public import CriticalCollapse.Proofs.GtCt14d.Step4Scalar
public import CriticalCollapse.Proofs.GtCt14d.ExpJets
public import CriticalCollapse.Proofs.GtCt14d.InverseJets
public import CriticalCollapse.Proofs.GtCt14d.AverageJets

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b

/-- Graph node GT-CT-14 (proof L.355–359): the lapse values on the ball lie in the
half-unit interval under the first threshold. -/
theorem ball_lapse_small {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    ∀ p ∈ deltaJ t₀ δ, |X.2.1 p| ≤ 1 / 2 := by
  intro p hp
  obtain ⟨h4, hd, hmd, -⟩ := ball_small_parameters hδ hδM hM
  have hb := ball_lapse_abs hδ hX hp
  have hm : 0 ≤ M := by linarith
  have hh := mul_le_mul_of_nonneg_left hp.2.1 (mul_nonneg hm (by linarith : 0 ≤ δ / 2))
  have hmd2 : M * δ ^ 2 ≤ δ / 4 := by nlinarith
  nlinarith

/-- Graph node GT-CT-14 (proof L.343,355–359): uniform jets of the radius, lapse,
regularized radius, and first scalar partials are bounded by the free radius. -/
theorem ball_jetBounds {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    JetDist 2 (deltaJ t₀ δ) X.1 (fun _ => 0) M ∧
    JetDist 2 (deltaJ t₀ δ) X.2.1 (fun _ => 0) M ∧
    JetDist 2 (deltaJ t₀ δ) (loc4R t₀ δ X.1) (fun _ => 0) M ∧
    ∀ d, JetDist 1 (deltaJ t₀ δ) (pd (deltaJ t₀ δ) d X.2.2) (fun _ => 0) M := by
  obtain ⟨h4, hd, -, -⟩ := ball_small_parameters hδ hδM hM
  have hm : 0 ≤ M := by linarith
  refine ⟨jetBound_two ?_ ?_ ?_, jetBound_two ?_ ?_ ?_, jetBound_two ?_ ?_ ?_, ?_⟩
  · intro p hp
    exact (ball_radius_source_bounds hδ hδM hM hX hp).2.1.trans (by linarith)
  · intro p hp d
    exact ((ball_radius_source_bounds hδ hδM hM hX hp).2.2.1 d).trans (by linarith)
  · intro p hp a b
    exact ((ball_radius_source_bounds hδ hδM hM hX hp).2.2.2.2 a b).trans (by linarith)
  · intro p hp
    exact (ball_lapse_small hδ hδM hM hX p hp).trans (by linarith)
  · intro p hp d
    exact ((ball_radius_source_bounds hδ hδM hM hX hp).2.2.2.1 d).trans (by linarith)
  · exact fun p hp a b => hX.2.2.2.1 p hp a b
  · intro p hp
    rw [loc4R_eq_avgI]
    have hb : ∀ q ∈ deltaJ t₀ δ, |partialU (deltaJ t₀ δ) X.1 q| ≤ 9 / 8 :=
      fun q hq => (ball_radius_source_bounds hδ hδM hM hX hq).2.2.1 true
    exact (abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 hb hp).trans (by linarith)
  · intro p hp d
    exact (ball_R_pd hδ hX d hp).trans (by nlinarith [hp.1, hp.2.1])
  · exact fun p hp a b => ball_R_pd2 hδ hX a b hp
  · intro d
    exact jetBound_one
      (fun p hp => (ball_scalar_jets_le_M hδ hδM hF hM hX hp).1 d)
      (fun p hp a => (ball_scalar_jets_le_M hδ hδM hF hM hX hp).2 a d)

end CriticalCollapse.GtCt14
