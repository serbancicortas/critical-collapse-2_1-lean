module

public import CriticalCollapse.Proofs.AxcEU2.Existence
public import CriticalCollapse.Proofs.AxcEU2.ClassSolution
public import CriticalCollapse.Proofs.AxcEU2.CornerNecessary
public import CriticalCollapse.Proofs.AxcEU2.Uniqueness
public import CriticalCollapse.Proofs.AxcEU2.ConstantScope
public import CriticalCollapse.Proofs.AxcEU2.Evolution

@[expose] public section

namespace CriticalCollapse.AxcEU2

open AxcEU AxcLip AxcK3Verified Set

/-- Graph node GT-AXC#existence (Theorem AXC-E, CTMAIN-ORDER §B.4
L.283-L.341): the explicit data-only cutoff gives the unique joint IF
solution in the source ball, C2 radius, C1 metric and quantitative geometry.
The scalar corner limits exist exactly under J1'; under that condition
the same joint solution reconstructs a C1-class solution with both actual
scalar edge functions. ScalarData retains the original H-E scalar values,
which the reduced-map Edges carrier stores only through their derivatives.
No regularity outside the closed source domains is assumed. -/
theorem gtAxcExistence {e : Edges} {ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (D : ScalarData e ηe) :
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
              reconstructedR e U z ≤ (1 + (1 / 50 : ℝ)) * (b * z.1 + a * z.2)) ∧
          ((HasCornerValue U.p (e.p₁ 0) ∧ HasCornerValue Q (e.q₂ 0)) ↔
            b * e.q₂ 0 = a * e.p₁ 0) ∧
          (∀ (V : Input η) (S : Field η),
            InBall (existencePi a b E₀) (existenceG a b E₀ Λ) V →
            IsIFSystem e ηe Λ V S → V = U ∧ S = Q) ∧
          (b * e.q₂ 0 = a * e.p₁ 0 →
            ∃ X : AxcGeo2.C1Class η Λ,
              X.r = reconstructedR e U ∧ X.ω = reconstructedOmega e U ∧
              HasIFEdges η e X.r X.ω X.φ ∧
              (∀ x ∈ Icc 0 η, X.φ (x, 0) = D.φ₁ x) ∧
              (∀ y ∈ Icc 0 η, X.φ (0, y) = D.φ₂ y)) := by
  have hj := gtAxcExistence_joint he hΛ
  refine ⟨hj.1, ?_⟩
  intro η hη hsmall
  obtain ⟨U, Q, hU, hIF, hQ, hr, hω, hcoeff, hlin⟩ := hj.2 η hη hsmall
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hG := existenceG_pos he.a_pos he.b_pos hE hΛ
  have hs := etaL_admissible hE hG hη.le hsmall
  have hPi : E₀ ≤ existencePi a b E₀ := by
    have hγ := slopeGamma_one_le he.a_pos he.b_pos
    unfold existencePi scalarBound
    nlinarith
  refine ⟨U, Q, hU, hIF, hQ, hr, hω, hcoeff, hlin,
    AxcEU.gtAxcExistence_corner_iff he hη hs.1 U hU hs.2.2.1 Q hIF, ?_, ?_⟩
  · intro V S hV hS
    exact AxcEU.gtAxcUniqueness_ifSystem he hΛ hη hPi hsmall V U S Q hV hU hS hIF
  · intro hc
    let X := reconstructedClass he hΛ hη hs.1 D U hU hs.2.2.1 Q hIF hc
    exact ⟨X, rfl, rfl, reconstructedClass_edges he hΛ hη hs.1 D U hU hs.2.2.1 Q hIF hc⟩

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.1 L.222-L.224):
the scalar-value carrier adds no assumption to H-E: it is inhabited by
the original prescribed primitives already present in HasEdgeData. -/
theorem scalarData_nonempty {e : Edges} {ηe a b E₀ : ℝ}
    (he : HasEdgeData e ηe a b E₀) : Nonempty (ScalarData e ηe) := by
  obtain ⟨φ₁, φ₂, h₁, h₂, hc, hp, hq⟩ := he.scalar_primitives
  exact ⟨⟨φ₁, φ₂, h₁, h₂, hc, hp, hq⟩⟩

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4(c)-(d),
L.295-L.296,L.339-L.341): J1' is exactly the obstruction to a C1-class
solution with both prescribed scalar edge values, at every source size.
The constructed solution also has C2 radius on the full closed quadrant. -/
theorem gtAxcExistence_c1_iff {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (D : ScalarData e ηe)
    (hη : 0 < η)
    (hsmall : η ≤ etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ)) :
    (∃ X : AxcGeo2.C1Class η Λ,
      ContDiffOn ℝ 2 X.r (quadrant η) ∧ HasIFEdges η e X.r X.ω X.φ ∧
      (∀ x ∈ Icc 0 η, X.φ (x, 0) = D.φ₁ x) ∧
      (∀ y ∈ Icc 0 η, X.φ (0, y) = D.φ₂ y)) ↔
      b * e.q₂ 0 = a * e.p₁ 0 := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hG := existenceG_pos he.a_pos he.b_pos hE hΛ
  have hs := etaL_admissible hE hG hη.le hsmall
  constructor
  · rintro ⟨X, _, hXE, _, _⟩
    exact gtAxcExistence_cornerNecessary he X hs.1 hXE
  · intro hc
    obtain ⟨U, Q, _, _, _, hr, _, _, _, _, _, hclass⟩ :=
      (gtAxcExistence he hΛ D).2 η hη hsmall
    obtain ⟨X, hxr, _, hXE, hφ₁, hφ₂⟩ := hclass hc
    refine ⟨X, ?_, hXE, hφ₁, hφ₂⟩
    rw [hxr]
    exact hr

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 L.283-L.296):
the C1 existence iff with the edge-domain cap separated explicitly from
the analytic constant, whose only parameters are a,b,E0 and |Lambda|. -/
theorem gtAxcExistence_c1_iff_scoped {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (D : ScalarData e ηe)
    (hη : 0 < η) (hηe : η ≤ ηe)
    (hsmall : η ≤ analyticCutoff a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ)) :
    (∃ X : AxcGeo2.C1Class η Λ,
      ContDiffOn ℝ 2 X.r (quadrant η) ∧ HasIFEdges η e X.r X.ω X.φ ∧
      (∀ x ∈ Icc 0 η, X.φ (x, 0) = D.φ₁ x) ∧
      (∀ y ∈ Icc 0 η, X.φ (0, y) = D.φ₂ y)) ↔
      b * e.q₂ 0 = a * e.p₁ 0 :=
  gtAxcExistence_c1_iff he hΛ D hη (le_etaL_iff.mpr ⟨hηe, hsmall⟩)

end CriticalCollapse.AxcEU2
