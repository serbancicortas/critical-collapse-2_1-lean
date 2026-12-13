module

public import CriticalCollapse.Proofs.Riia291.EnergyCalculus

@[expose] public section

namespace CriticalCollapse.Riia291

open Set MeasureTheory Rii283.Bulk

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1697–1734): equality on the exact source
integration domain suffices to replace an integrand. -/
lemma regionIntegral_congr_on {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn) (hnd : coordV n (vCurve c Λ u) < V)
    {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g (regionIIRect n c Λ uIn u V)) :
    regionIntegral n c Λ u V f = regionIntegral n c Λ u V g := by
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  unfold regionIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  apply intervalIntegral.integral_congr
  intro W hW
  exact hfg (hgeom.2.2.2.2 t ht W hW)

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1697–1734): source integral linearity. -/
lemma regionIntegral_add {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn) (hnd : coordV n (vCurve c Λ u) < V)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (regionIIRect n c Λ uIn u V))
    (hg : ContinuousOn g (regionIIRect n c Λ uIn u V)) :
    regionIntegral n c Λ u V (fun q => f q + g q) =
      regionIntegral n c Λ u V f + regionIntegral n c Λ u V g :=
  iterated_add hn hc hΛ hp hnd hf hg

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1697–1734): coefficients in source integrals. -/
lemma regionIntegral_const_mul (n : ℕ) (c Λ u V A : ℝ) (f : ℝ × ℝ → ℝ) :
    regionIntegral n c Λ u V (fun q => A * f q) = A * regionIntegral n c Λ u V f :=
  iterated_const_mul n c Λ u V A f

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1697–1734): linearity for a finite error decomposition. -/
lemma regionIntegral_list_sum {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn) (hnd : coordV n (vCurve c Λ u) < V)
    (fs : List (ℝ × ℝ → ℝ))
    (hfs : ∀ f ∈ fs, ContinuousOn f (regionIIRect n c Λ uIn u V)) :
    regionIntegral n c Λ u V (fun q => (fs.map (fun f => f q)).sum) =
      (fs.map (regionIntegral n c Λ u V)).sum := by
  induction fs with
  | nil => simp [regionIntegral]
  | cons f fs ih =>
    have hf := hfs f (by simp)
    have htail : ∀ g ∈ fs, ContinuousOn g (regionIIRect n c Λ uIn u V) :=
      fun g hg => hfs g (by simp [hg])
    have hcont := continuousOn_list_sum fs htail
    simp only [List.map_cons, List.sum_cons]
    rw [regionIntegral_add hn hc hΛ hp hnd hf hcont, ih htail]

end CriticalCollapse.Riia291
