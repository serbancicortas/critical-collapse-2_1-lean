module

public import CriticalCollapse.Proofs.AxcC1F.Bounds
public import CriticalCollapse.Proofs.AxcC1F.Kernel
public import CriticalCollapse.Proofs.AxcE3.Theorem

@[expose] public section

namespace CriticalCollapse.AxcC1F

open AxcEU AxcLip AxcK3Verified Set

/-- The analytic existence size of CTMAIN-ORDER B.4 L.283-L.289, with
Pi and G substituted in the prescribed noncircular order. Its parameters
are exactly a,b,E0,L=|Lambda|; the edge interval is capped separately. -/
noncomputable def existenceCutoff (a b E₀ L : ℝ) : ℝ :=
  AxcEU2.analyticCutoff a b E₀ L (existencePi a b E₀)
    (sourceBound a b E₀ L (slopeGamma a b) (existencePi a b E₀))

/-- The explicit coefficient C in 's perturbative factor,
CTMAIN-ORDER B.3 L.279-L.280 and B.4 L.289,L.304. The geometric error
is kappa <= (E0+G) eta / min(a,b), and Kernel gives C=40(E0+G)/(3 min(a,b)).
Thus C depends only on a,b,E0,L=|Lambda|, in the same order as eta0. -/
noncomputable def perturbationCoefficient (a b E₀ L : ℝ) : ℝ :=
  (40 / 3 : ℝ) * ((E₀ + sourceBound a b E₀ L (slopeGamma a b)
    (existencePi a b E₀)) / min a b)

/-- Prescribed H-E data for a C1-class solution, CTMAIN-ORDER B.1
L.222-L.235 and B.4(c) L.295. The original scalar primitives are retained
in addition to the six traces used by the reduced map; this fixes the
common additive scalar constant. -/
def HasData {e : Edges} {η ηe Λ : ℝ} (D : ScalarData e ηe)
    (X : AxcGeo2.C1Class η Λ) : Prop :=
  HasIFEdges η e X.r X.ω X.φ ∧
    (∀ x ∈ Icc 0 η, X.φ (x, 0) = D.φ₁ x) ∧
    (∀ y ∈ Icc 0 η, X.φ (0, y) = D.φ₂ y)

/-- Graph node GT-AXC#c1-solution (CTMAIN-ORDER B.4 L.283-L.289):
the analytic existence cutoff is positive and uses only a,b,E0,|Lambda|,
independently of the length of the supplied edge interval. -/
theorem existenceCutoff_pos {e : Edges} {ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) :
    0 < existenceCutoff a b E₀ |Λ| := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  exact AxcEU2.analyticCutoff_pos he.a_pos he.b_pos hE (abs_pos.mpr hΛ.ne)
    (existencePi_pos he.a_pos he.b_pos hE) (existenceG_pos he.a_pos he.b_pos hE hΛ)

/-- Graph node GT-AXC#c1-solution (CTMAIN-ORDER B.3
L.279-L.280, B.4 L.283-L.305): at every admissible source size, the
two-step norm factor is bounded by precisely (pi/2-1)(1+C eta)+C eta<1.
The explicit C depends only on the recorded data parameters. This is a
certificate for the variable-coefficient scalar step; the joint map's
weighted 3/4 contraction is the landed AXC-E construction. -/
theorem gtAxcC1Solution_contraction {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 ≤ η)
    (hsmall : η ≤ existenceCutoff a b E₀ |Λ|) :
    let K := (E₀ + existenceG a b E₀ Λ) / min a b
    let C := perturbationCoefficient a b E₀ |Λ|
    AxcK.axcLambda (K * η) ≤ (Real.pi / 2 - 1) * (1 + C * η) + C * η ∧
      (Real.pi / 2 - 1) * (1 + C * η) + C * η < 1 := by
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have hG := existenceG_pos he.a_pos he.b_pos hE hΛ
  have hm : 0 < min a b := lt_min he.a_pos he.b_pos
  have hgeo := (etaL_admissible hE hG hη hsmall).2.2.1
  have hk0 : 0 ≤ (E₀ + existenceG a b E₀ Λ) / min a b * η := by positivity
  have hk1 : (E₀ + existenceG a b E₀ Λ) / min a b * η ≤ 1 / 50 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact hgeo
  have hk := (gtAxcC1Solution_kernel ⟨hk0, hk1⟩).2
  have hc : perturbationCoefficient a b E₀ |Λ| * η =
      40 * ((E₀ + existenceG a b E₀ Λ) / min a b * η) / 3 := by
    dsimp only [perturbationCoefficient, existenceG]
    ring
  dsimp only
  rw [hc]
  exact hk

/-- Graph node GT-AXC#c1-solution (CTMAIN-ORDER B.4(c)-(d)
L.295-L.296,L.339-L.341; AxcE3): the full source C1-class existence
conclusion, without imposing C2 radius in the quantified solution class,
is equivalent to J1'. Both scalar edge values are prescribed. -/
theorem gtAxcC1Solution_existence_iff {e : Edges} {η ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (D : ScalarData e ηe)
    (hη : 0 < η) (hηe : η ≤ ηe) (hsmall : η ≤ existenceCutoff a b E₀ |Λ|) :
    (∃ X : AxcGeo2.C1Class η Λ, HasData D X) ↔ b * e.q₂ 0 = a * e.p₁ 0 :=
  AxcE3.gtAxcExistence_c1_iff_scoped he hΛ D hη hηe hsmall

/-- Graph node GT-AXC#c1-solution (CTMAIN-ORDER B.4-B.5
L.291-L.363): existence and step-5 uniqueness assembled from AXC-E and
AXC-U. Under H-E and J1', every admissible positive quadrant has a joint
C1 solution with C2 radius and positive radius off the corner (in
C1Class), both prescribed scalar edge values, and the integral equations
including the two absolutely convergent square-root transports. The witness
retains the AXC-E in-ball, Q and slope bounds, corner-value equivalence, and
full-quadrant IF uniqueness, as well as the C1 metric and linear radius bounds.
Every
C1-class competitor with the same data agrees near the corner, at the
explicit positive size computed from both solutions' source sup norms.
This is stronger than 's comparison against one regular solution;
no regular partner or extra boundedness premise is imposed. -/
theorem gtAxcC1Solution {e : Edges} {ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (D : ScalarData e ηe)
    (hc : b * e.q₂ 0 = a * e.p₁ 0) :
    0 < existenceCutoff a b E₀ |Λ| ∧
      ∀ η : ℝ, 0 < η → η ≤ ηe → η ≤ existenceCutoff a b E₀ |Λ| →
        ∃ U : Input η, ∃ Q : Field η, ∃ X : AxcGeo2.C1Class η Λ,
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
          (X.r = reconstructedR e U ∧ X.ω = reconstructedOmega e U ∧ HasData D X) ∧
          ContDiffOn ℝ 2 X.r (quadrant η) ∧
          AxcGeo2.IsIFSolution η Λ X.r X.ω X.φ ∧
          (∀ z ∈ quadrant η,
            (1 - (1 / 50 : ℝ)) * (b * z.1 + a * z.2) ≤ X.r z ∧
              X.r z ≤ (1 + (1 / 50 : ℝ)) * (b * z.1 + a * z.2)) ∧
          ∀ Y : AxcGeo2.C1Class η Λ, HasData D Y →
            0 < comparisonCutoff a b E₀ X Y ∧
              ∀ η' : ℝ, η' ≤ min η (comparisonCutoff a b E₀ X Y) →
                EqOn X.r Y.r (quadrant η') ∧ EqOn X.ω Y.ω (quadrant η') ∧
                  EqOn X.φ Y.φ (quadrant η') := by
  refine ⟨existenceCutoff_pos he hΛ, ?_⟩
  intro η hη hηe hsmall
  have hs : η ≤ etaL ηe a b E₀ |Λ| (existencePi a b E₀) (existenceG a b E₀ Λ) :=
    AxcEU2.le_etaL_iff.mpr ⟨hηe, hsmall⟩
  obtain ⟨U, Q, hU, hIF, hQ, hr, hω, hcoeff, hlin, hcorner, huniq, hclass⟩ :=
    (AxcEU2.gtAxcExistence he hΛ D).2 η hη hs
  obtain ⟨X, hxr, hxω, hXE, hφ₁, hφ₂⟩ := hclass hc
  refine ⟨U, Q, X, hU, hIF, hQ, hr, hω, ?_⟩
  refine ⟨hcoeff, ?_⟩
  refine ⟨hlin, ?_⟩
  refine ⟨hcorner, ?_⟩
  refine ⟨huniq, ?_⟩
  refine ⟨⟨hxr, hxω, ⟨hXE, hφ₁, hφ₂⟩⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [hxr]
    exact hr
  · refine ⟨(AxcGeo2.gtAxcIfForm X).1, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [hxr]
      exact hlin
    · intro Y hY
      exact gtAxcC1Solution_uniqueness he X Y hηe hXE hY.1
        (fun y hy => (hφ₂ y hy).trans (hY.2.2 y hy).symm)

end CriticalCollapse.AxcC1F
