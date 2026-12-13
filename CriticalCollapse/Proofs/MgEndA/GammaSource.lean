module

public import CriticalCollapse.Proofs.MgEndA.GammaGauge
public import CriticalCollapse.Proofs.MgEndA.Gamma

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology B0 DoubleNull Elem CextO

/-- The physical renormalized lapse gamma = Omega squared / partialV r,
arXiv v1 L.847-849, with the frozen within-domain
outgoing derivative on the original physical chart domain. -/
noncomputable def physicalGamma (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Ω2 p / partialV D r p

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


/-- Graph node MG-APP-MASS#gamma-asymptotics,
ALL source clauses: the actual forward datum obeys the physical gamma
scaling law on the entire cone; the exact exponential decays to zero and
the background relative error is eventually at most 1/100. The named open
inputs are FULL SOL, EXTPOS and BOTH gamma-background expansions. -/
theorem mgAppMass_gammaAsymptotics_of_inputs {C : ℝ} (e0 e1 : ℝ × ℝ → ℝ)
    (hGammaBackgroundExterior : ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0,
      physicalGamma (b0P n uIn V0) Ω2 r (u,V) =
        physicalGamma (b0P n uIn V0) Ω2 r (u,0) * (1+e0 (u,V)) ∧
      |e0 (u,V)| ≤ C * V * |u| ^ (b0c n^2+1) ∧
      physicalGamma (b0P n uIn V0) Ω2 r (u,V) =
        (4*(b0c n^2+2)/|Λ|) * |u|^(-2 : ℝ) * (1+e1 (u,V)) ∧
      |e1 (u,V)| ≤ C * |u| ^ (2-b0alpha n)) :
    (∀ ε > 0, uEps ε ∈ Ico uIn 0 → ∀ V ∈ forwardConeInterval n V0 ε,
      Elem.dataGamma (forwardRadius r V0 ε) (forwardDatum n r φ V0 ε) (r (uEps ε,V)) =
        (2:ℝ)^(ε*(2-ε)) *
          (physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V))^((1-ε)^2)) ∧
    (∀ ε > 0, |uEps ε| ^ (2-b0alpha n) =
      Real.exp (-((2-b0alpha n)*Real.log 4)/(2*ε))) ∧
    Tendsto (fun ε : ℝ => |uEps ε| ^ (2-b0alpha n)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => e1 (uEps ε,V0)) (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      physicalGamma (b0P n uIn V0) Ω2 r (uEps ε,V0) =
        (4*(b0c n^2+2)/|Λ|) * |uEps ε|^(-2 : ℝ) * (1+e1 (uEps ε,V0)) ∧
      |e1 (uEps ε,V0)| ≤ C * |uEps ε| ^ (2-b0alpha n) ∧
      |e1 (uEps ε,V0)| ≤ 1/100 ∧
      C * |uEps ε| ^ (2-b0alpha n) ≤ 1/100 := by
  have hdec := mgAppMass_gammaDecay n hn
  have hphys := mgAppMass_gammaPhysical_small_of_inputs hn huIn hV0.le
    (physicalGamma (b0P n uIn V0) Ω2 r) e0 e1 hGammaBackgroundExterior
  refine ⟨?_,hdec.1,hdec.2,hphys.1,hphys.2⟩
  intro ε hε hu V hV
  rw [mgAppMass_gammaModel,
    mgAppMass_backgroundGamma_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos hε hu V hV]
  rfl

end
end CriticalCollapse.MgEndA
