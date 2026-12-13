module

public import CriticalCollapse.Proofs.Riasm275.MetricCentreSecondJet

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810): the
quadratic centre jet depends continuously on its two scalar coefficients. -/
theorem centreQuadraticJet_continuousOn {T : Type*} [TopologicalSpace T]
    {S : Set T} {A B : T → ℝ} (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (k l i j : Fin 3) : ContinuousOn (fun t => centreQuadraticJet (A t) (B t) k l i j) S := by
  by_cases h11 : k = 1 ∧ l = 1
  · rcases h11 with ⟨rfl,rfl⟩
    fin_cases i <;> fin_cases j <;> simp [centreQuadraticJet] <;> fun_prop
  · by_cases h22 : k = 2 ∧ l = 2
    · rcases h22 with ⟨rfl,rfl⟩
      fin_cases i <;> fin_cases j <;> simp [centreQuadraticJet] <;> fun_prop
    · by_cases h12 : (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1)
      · rcases h12 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        all_goals fin_cases i <;> fin_cases j <;> simp [centreQuadraticJet] <;> fun_prop
      · dsimp only [centreQuadraticJet]
        simp only [h11,h22,h12,↓reduceIte]
        exact continuousOn_const

/-- Graph node RIA-SG, regular-chart bridge (arXiv v1 L.810,L756-L762):
the actual second metric jet is continuous along the entire centre line,
including its initial endpoint. The remaining C² issue concerns approaches
transverse to the centre, rather than continuity along the centre itself. -/
theorem cartesianSecondJet_continuousOn_centre_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) (k l i j : Fin 3) :
    let D := regionK (c^2) K uIn
    ContinuousOn (fun t => cartesianSecondJet D Ω r ![t,0,0] k l i j) (Ico uIn 0) := by
  let D := regionK (c^2) K uIn
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hφ : ContDiffOn ℝ (0+1 : ℕ) φ D := hs.2.2.2.2.1.of_le (by norm_num)
  have hu := (Calc.contDiffOn_partialU (n := 0) hs.2.1 hφ).continuousOn
  have hv := (Calc.contDiffOn_partialV (n := 0) hs.2.1 hφ).continuousOn
  have hd : ContinuousOn (fun t : ℝ => (t,t)) (Ico uIn 0) := continuousOn_id.prodMk continuousOn_id
  have hm : MapsTo (fun t : ℝ => (t,t)) (Ico uIn 0) D := fun t ht =>
    riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hA : ContinuousOn (fun t => 2*partialU D φ (t,t)*partialV D φ (t,t)-Λ) (Ico uIn 0) :=
    ((continuousOn_const.mul (hu.comp hd hm)).mul (hv.comp hd hm)).sub continuousOn_const
  apply (centreQuadraticJet_continuousOn hA (continuousOn_const (c := -Λ/3)) k l i j).congr
  intro t ht
  exact congrArg (fun J => J k l i j)
    (cartesianSecondJet_region hΛ hc hc1 hK huIn hcut hs hpos hcentre ht)

end CriticalCollapse.Riasm275.MetricBridge
