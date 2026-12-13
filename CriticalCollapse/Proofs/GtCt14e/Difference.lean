module

public import CriticalCollapse.Proofs.GtCt14d.Lipschitz

@[expose] public section
namespace CriticalCollapse.GtCt14e
open Set Abel Loc4 Loc4b S0R SideS DsS3 SmallSet2.Unique CriticalCollapse.GtCt14

/-- Graph node GT-CT-14 (proof L.356–359): all three sources have uniformly Lipschitz jets
on balls with common radius; the two centre data may differ. The nonnegativity of the
distance is derived from the `TripleDist` premise (zero-order clause at `(0, t₀)`). -/
theorem sourceDifferenceJets {Λ t₀ δ M ε : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hMG : 4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ G M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    JetDist 2 (deltaJ t₀ δ) (radiusSource Λ X) (radiusSource Λ Y) (radiusJetConstant M * ε) ∧
    JetDist 1 (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) (lapseSource Λ t₀ δ Y) (lapseJetConstant M * ε) ∧
    JetDist 1 (deltaJ t₀ δ) (scalarSource t₀ δ X) (scalarSource t₀ δ Y) (scalarJetConstant M * ε) := by
  have hp0 : ((0 : ℝ), t₀) ∈ deltaJ t₀ δ := ⟨le_rfl, by linarith, by simp, by linarith⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h.1.zero _ hp0)
  exact CriticalCollapse.GtCt14.sourceDifferenceJets hδ hδM hε hF hG hMF hMG hX hY h

/-- Graph node GT-CT-14 (proof L.368): source differences on two balls with different
data, including the sole nonvanishing centre contribution in the lapse source. The
nonnegativity of the distance is derived from the `TripleDist` premise. -/
theorem sourceDifferenceBounds_wide {Λ t₀ δ M ε : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hMG : 4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ G M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    let D := deltaJ t₀ δ
    let C := sourceConstant M
    let dF := fC2Norm t₀ δ (fun t => F t - G t)
    (∀ p ∈ D, ∀ d, |pd D d (fun q => radiusSource Λ X q - radiusSource Λ Y q) p| ≤ C * ε * (δ / 2)) ∧
    (∀ p ∈ D, ∀ a b, |pd D a (pd D b (fun q => radiusSource Λ X q - radiusSource Λ Y q)) p| ≤ C * ε) ∧
    (∀ p ∈ D, |lapseSource Λ t₀ δ X p - lapseSource Λ t₀ δ Y p| ≤ C * ε * (δ / 2) + 2 * M * dF) ∧
    (∀ p ∈ D, ∀ d, |pd D d (fun q => lapseSource Λ t₀ δ X q - lapseSource Λ t₀ δ Y q) p| ≤ C * ε) ∧
    (∀ p ∈ D, |scalarSource t₀ δ X p - scalarSource t₀ δ Y p| ≤ C * ε * p.1) ∧
    sideC1Norm t₀ δ (fun q => scalarSource t₀ δ X q - scalarSource t₀ δ Y q) ≤ C * ε := by
  have hp0 : ((0 : ℝ), t₀) ∈ deltaJ t₀ δ := ⟨le_rfl, by linarith, by simp, by linarith⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h.1.zero _ hp0)
  exact CriticalCollapse.GtCt14.sourceDifferenceBounds_wide hδ hδM hε hF hG hMF hMG hX hY h

/-- Graph node GT-CT-14 (proof L.368): changing the data adds a bounded free-solution
term to the contraction estimate. The nonnegativity of the distance is derived from the
`TripleDist` premise. -/
theorem gtCt14Map_difference {Λ t₀ δ M ε : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14 M)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hMG : 4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ G M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    TripleDist (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) (gtCt14Map Λ t₀ δ G Y)
      (ε / 2 + (2 * M + 1) * fC2Norm t₀ δ (fun t => F t - G t)) := by
  have hp0 : ((0 : ℝ), t₀) ∈ deltaJ t₀ δ := ⟨le_rfl, by linarith, by simp, by linarith⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h.1.zero _ hp0)
  exact CriticalCollapse.GtCt14.gtCt14Map_difference hδ hδ14 hε hF hG hMF hMG hX hY h

end CriticalCollapse.GtCt14e
