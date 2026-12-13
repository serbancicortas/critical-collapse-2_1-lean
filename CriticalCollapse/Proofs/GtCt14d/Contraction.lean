module

public import CriticalCollapse.Proofs.GtCt14d.SourceBounds

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Abel Loc4 Loc4b S0R SmallSet2.Unique

/-- The small-triangle threshold of : the minimum
of the lapse/radius, scalar, and contraction thresholds, depending only on the free radius. -/
noncomputable def delta14 (M : ℝ) : ℝ :=
  min (1 / (4 * M)) (min (1 / (40 * M ^ 3)) (1 / (4 * sourceConstant M)))

/-- Graph node GT-CT-14 (proof L.359–362): positivity and all three required smallness
conditions for the chosen threshold. -/
theorem delta14_properties {M δ : ℝ} (hM : 4 ≤ M) (hδ : δ ≤ delta14 M) :
    0 < delta14 M ∧ 4 * M * δ ≤ 1 ∧ 40 * M ^ 3 * δ ≤ 1 ∧
      4 * sourceConstant M * δ ≤ 1 := by
  have hm : 0 < M := by linarith
  have hc : 0 < sourceConstant M := by linarith [(sourceConstant_bounds hm.le).1]
  have hp : 0 < delta14 M := by dsimp [delta14]; positivity
  have h1 : δ ≤ 1 / (4 * M) := hδ.trans (min_le_left _ _)
  have h2 : δ ≤ 1 / (40 * M ^ 3) := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : δ ≤ 1 / (4 * sourceConstant M) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh1 := (le_div_iff₀ (by positivity : 0 < 4 * M)).1 h1
  have hh2 := (le_div_iff₀ (by positivity : 0 < 40 * M ^ 3)).1 h2
  have hh3 := (le_div_iff₀ (by positivity : 0 < 4 * sourceConstant M)).1 h3
  exact ⟨hp, by nlinarith, by nlinarith, by nlinarith⟩

/-- Graph node GT-CT-14 (proof L.355–359): full invariance of the ball bounds. -/
theorem gtCt14Map_invariant {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hδS : 40 * M ^ 3 * δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) : BallBounds t₀ δ F M (gtCt14Map Λ t₀ δ F X) :=
  ⟨gtCt14Map_radius_invariant hδ hδM hM hX,
    gtCt14Map_lapse_invariant hδ hδM hF hM hX,
    gtCt14Map_scalar_invariant hδ hδM hδS hF hM hX⟩

/-- Graph node GT-CT-14 (proof L.356–362): the map halves the complete classical jet
distance on the ball, with the source estimates discharged. -/
theorem gtCt14Map_contraction {Λ t₀ δ M ε : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hδC : 4 * sourceConstant M * δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X Y : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ F M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    TripleDist (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) (gtCt14Map Λ t₀ δ F Y) (ε / 2) := by
  obtain ⟨h4, hd, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hp0 : ((0 : ℝ), t₀) ∈ deltaJ t₀ δ := ⟨le_rfl, by linarith, by simp, by linarith⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h.1.zero _ hp0)
  set C := sourceConstant M
  obtain ⟨ha, hb, hc, he, hB, hg⟩ := sourceDifferenceBounds hδ hδM hF hM hX hY h
  have hh := gtCt14Map_tripleDist_of_sources hδ (by linarith) hF hmd2 hX hY
    (a := C * ε * (δ / 2)) (b := C * ε) (c := C * ε * (δ / 2))
    (e := C * ε) (B := C * ε) (g := C * ε)
    (fun p hp => ⟨ha p hp true, ha p hp false⟩)
    (fun p hp => hb p hp false false) hc
    (fun p hp => ⟨he p hp true, he p hp false⟩) hB hg
  apply hh.mono
  have hs : 2 * C * δ * ε ≤ ε / 2 := by
    have hx := mul_le_mul_of_nonneg_right hδC hε
    dsimp [C]
    nlinarith
  apply max_le _ (max_le _ _) <;> nlinarith

/-- Graph node GT-CT-14 (proof L.343–365): existence of a fixed point in the ball,
with positive regularized radius, for the explicit threshold and arbitrary admissible data. -/
theorem gtCt14_exists_fixedPoint {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14 M) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) :
    ∃ X ∈ gtCt14Ball Λ t₀ δ F M, (∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p) ∧
      EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ) := by
  have h4 : 4 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨-, hδM, hδS, hδC⟩ := delta14_properties h4 hδ14
  obtain ⟨-, hd, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  exact gtCt14_exists_of_steps45 hδ hF hmd2
    (fun X hX => gtCt14Map_invariant hδ hδM hδS hF hM hX)
    (fun X hX Y hY ε he => gtCt14Map_contraction hδ hδM hδC hF hM hX hY he)
    ⟨startTriple Λ t₀ δ F, startTriple_mem hδ (by linarith) hF hM⟩

end CriticalCollapse.GtCt14
