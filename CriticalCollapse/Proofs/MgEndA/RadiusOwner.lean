module

public import CriticalCollapse.Proofs.MgEndA.RadiusCharts

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem CextO
open scoped ContDiff

section
variable {n : ℕ} {Λ κ uIn V0 ε : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hn : 4 ≤ n) (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
variable
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))

include hn hΛ huIn hV0 hB0Sol hB0Extpos


/-- Graph node MG-APP-DATA#radius-map-data:
ALL source clauses in one direct conjunction, including the two chart
regularities, exact radius images, both inverse regularities, their agreement,
and the C3 datum on the entire closed area interval. -/
theorem mgAppData_radiusMap_of_inputs (hε : 0 < ε) (hu : uEps ε ∈ Ico uIn 0) :
    (StrictMonoOn (fun V => r (uEps ε,V)) (forwardConeInterval n V0 ε) ∧
    ContDiffOn ℝ 4 (fun V => r (uEps ε,V)) (forwardConeInterval n V0 ε) ∧
    (∀ V ∈ forwardConeInterval n V0 ε,
      derivWithin (fun W => r (uEps ε,W)) (forwardConeInterval n V0 ε) V =
        partialV (b0P n uIn V0) r (uEps ε,V) ∧
      0 < derivWithin (fun W => r (uEps ε,W)) (forwardConeInterval n V0 ε) V) ∧
    r (uEps ε,b0VGamma n (uEps ε)) = 0 ∧
    0 < forwardRadius r V0 ε ∧
    (fun V => r (uEps ε,V)) '' forwardConeInterval n V0 ε = Icc 0 (forwardRadius r V0 ε) ∧
    ContDiffOn ℝ 4 (forwardAreaInverse n r V0 ε) (Icc 0 (forwardRadius r V0 ε)) ∧
    (∀ V ∈ forwardConeInterval n V0 ε, forwardAreaInverse n r V0 ε (r (uEps ε,V)) = V) ∧
    ContDiffOn ℝ 3 (forwardDatum n r φ V0 ε) (Icc 0 (forwardRadius r V0 ε))) ∧
    ((∀ k : ℕ, ContDiffOn ℝ k (fun v => r (toUV n (uEps ε,v))) (Ico (uEps ε) 0)) ∧
    StrictMonoOn (fun v => r (toUV n (uEps ε,v))) (Ico (uEps ε) 0) ∧
    (fun v => r (toUV n (uEps ε,v))) '' Ico (uEps ε) 0 = Ico 0 (r (uEps ε,0)) ∧
    ContDiffOn ℝ ∞ (paperAreaInverse n r ε) (Ico 0 (r (uEps ε,0))) ∧
    (∀ ρ ∈ Ico 0 (r (uEps ε,0)),
      b0Vchart n (paperAreaInverse n r ε ρ) = forwardAreaInverse n r V0 ε ρ) ∧
    ContDiffOn ℝ ∞ (forwardDatum n r φ V0 ε) (Ico 0 (r (uEps ε,0)))) := by
  exact ⟨mgAppData_radiusV_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos hε hu,
    mgAppData_radiusPaper_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos hε hu⟩

end
end CriticalCollapse.MgEndA
