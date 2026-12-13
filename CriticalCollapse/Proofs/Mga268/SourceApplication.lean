module

public import CriticalCollapse.Proofs.Mga268.ConeRadius
public import CriticalCollapse.Proofs.Mga268.Maximal

@[expose] public section

namespace CriticalCollapse.Mga268

open Set CextO

/-- Graph node MG-APP#non-vacuity:
for every permitted epsilon the actual source datum has a classical C2
development, and hence a unique maximal C2 development. The concrete radius,
datum and cone interval are the existing source carriers. The source cone
premises below are its C4 radius map, zero centre value, positive radius
derivative and positive outer coordinate (L813–825; arXiv v1 L.2361–2365).
In particular, positivity of R_eps is proved here, not a root hypothesis.
Lambda < 0 is the standing MASS-GAP setting. No uniform constant is chosen. -/
theorem mgApp_nonVacuity {Λ V0 ε1 ε : ℝ} {n : ℕ} (_hn : 4 ≤ n)
    {rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hV0 : 0 < V0) (hε : ε ∈ Ioo 0 ε1)
    (hr : ContDiffOn ℝ 4 (fun V => rbg (Elem.uEps ε, V)) (forwardConeInterval n V0 ε))
    (hcentre : rbg (Elem.uEps ε, -|Elem.uEps ε| ^ (1 / (2 * (n : ℝ)))) = 0)
    (hderiv : ∀ V ∈ forwardConeInterval n V0 ε,
      0 < derivWithin (fun W => rbg (Elem.uEps ε, W)) (forwardConeInterval n V0 ε) V)
    (hφ : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε)
      (Icc 0 (forwardRadius rbg V0 ε))) :
    (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ (forwardRadius rbg V0 ε)
        (forwardDatum n rbg φbg V0 ε) D Ω r φ) ∧
    (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
        (forwardDatum n rbg φbg V0 ε) D Ω r φ ∧
      ∀ (D' : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Λ (forwardRadius rbg V0 ε)
          (forwardDatum n rbg φbg V0 ε) D' Ω' r' φ' →
        D' = D ∧ EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D) := by
  have hR := mgApp_forwardRadius_pos hε.1 hV0 hr.continuousOn hcentre hderiv
  exact ⟨mgApp_nonVacuity_of_posRadius hΛ hR hφ,
    gtMax2_exists_unique hΛ hR (Or.inl hφ)⟩

end CriticalCollapse.Mga268
