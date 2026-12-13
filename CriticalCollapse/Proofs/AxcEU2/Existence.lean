module

public import CriticalCollapse.Proofs.AxcEU.FixedPointSystem
public import CriticalCollapse.Proofs.AxcEU.PrimitiveRegularity

@[expose] public section

namespace CriticalCollapse.AxcEU2

open AxcEU AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(a)-(b), L.292-L.332):
the source's explicitly ordered positive cutoff gives a joint IF-solution
with r in C2 and omega in C1 on the entire closed quadrant, positive radius
off c, the prescribed scalar bounds, and the two-sided slope/linear bounds.
The corner-continuity and scalar-primitive clauses are separate obligations. -/
theorem gtAxcExistence_joint {e : Edges} {ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) :
    0 < etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ) ∧
      ∀ (η : ℝ), 0 < η →
        η ≤ etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ) →
        ∃ (U : Input η) (Q : Field η),
          InBall (existencePi a b E₀) (existenceG a b E₀ Λ) U ∧
          IsIFSystem e ηe Λ U Q ∧
          ‖Q‖ ≤ qBound E₀ (slopeGamma a b) (existencePi a b E₀) ∧
          ContDiffOn ℝ 2 (reconstructedR e U) (quadrant η) ∧
          ContDiffOn ℝ 1 (reconstructedOmega e U) (quadrant η) ∧
          (∀ z ∈ quadrant η,
            |radiusA η (reconstructedR e U) z - a| ≤ (1 / 50) * a ∧
            |radiusB η (reconstructedR e U) z - b| ≤ (1 / 50) * b) ∧
          (∀ z ∈ quadrant η,
            (1 - (1 / 50 : ℝ)) * (b * z.1 + a * z.2) ≤ reconstructedR e U z ∧
              reconstructedR e U z ≤ (1 + (1 / 50 : ℝ)) * (b * z.1 + a * z.2)) := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hP := existencePi_pos he.a_pos he.b_pos hE
  have hG := existenceG_pos he.a_pos he.b_pos hE hΛ
  refine ⟨etaL_pos he.eta_pos he.a_pos he.b_pos hE (abs_pos.mpr hΛ.ne) hP hG, ?_⟩
  intro η hη hsmall
  obtain ⟨U, Q, hU, hIF, hQ, _, hω⟩ := gtAxcExistence_ifSystem he hΛ hη hsmall
  have hs := etaL_admissible hE hG hη.le hsmall
  let R := reconstructedRadius he hη hs.1 U hU hs.2.2.1
  refine ⟨U, Q, hU, hIF, hQ, gtAxcExistence_radius_C2 he hη hs.1 U Q hIF, hω, ?_, ?_⟩
  · intro z hz
    have hA := R.bound_A z hz
    have hB := R.bound_B z hz
    dsimp only [R, reconstructedRadius] at hA hB
    exact ⟨abs_le.mpr ⟨by linarith [hA.1], by linarith [hA.2]⟩,
      abs_le.mpr ⟨by linarith [hB.1], by linarith [hB.2]⟩⟩
  · intro z hz
    exact R.linear_bounds hz.1 hz.2

end CriticalCollapse.AxcEU2
