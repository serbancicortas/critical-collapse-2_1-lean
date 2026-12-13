module

public import CriticalCollapse.Proofs.Core239.VcExistence
public import CriticalCollapse.Proofs.Core239.FrozenUniqueness

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GtCt14 Loc4 Abel GtCore148 ReadyD179 Inv216 Flat CentreExt SmallSet2.Unique
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-VC: the full arbitrary-vertex
pinned continuation, with the source constant scope, closed old-triangle
agreement, prescribed area-radius cone datum, frozen C² regular-centre
solution, finite Z₂ and scalar X-alpha norms, and uniqueness among all
source classical C² solutions with those cone data. No lower-norm or
Holder restriction is imposed on the uniqueness competitor. -/
theorem ctxVc {Λ α t₀ η L M : ℝ} {F ψ : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hη : 0 < η)
    (hF : MemC2Holder (α - 1 / 2) η (fun t => F (t₀ + t)))
    (hX : X ∈ classUJ Λ F t₀ η) (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ M)
    (hcone : ∀ v ∈ Icc t₀ (t₀ + η),
      X.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ X v))
    (hgap : C3xCont212.coneRadius t₀ X (t₀ + η) < L)
    (hsmall : η ≤ vcEtaBar Λ α (kappa2 t₀ η F + 1)) :
    ∃ (ε : ℝ) (G : ℝ → ℝ) (Y : Triple), 0 < ε ∧
      ε = vcEpsilon Λ α (kappa2 t₀ η F)
        (holderSemi (α - 1 / 2) η (iteratedDerivWithin 2 (fun t => F (t₀ + t)) (Icc 0 η)))
        M (L - C3xCont212.coneRadius t₀ X (t₀ + η)) hα (le_max_left _ _) (sub_pos.mpr hgap) ∧
      MemC2Holder (α - 1 / 2) (η + ε) (fun t => G (t₀ + t)) ∧
      EqOn G F (Icc t₀ (t₀ + η)) ∧ Y ∈ classUJ Λ G t₀ (η + ε) ∧
      (EqOn Y.1 X.1 (deltaJ t₀ η) ∧ EqOn Y.2.1 X.2.1 (deltaJ t₀ η) ∧
        EqOn Y.2.2 X.2.2 (deltaJ t₀ η)) ∧
      (∀ v ∈ Icc t₀ (t₀ + (η + ε)),
        Y.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ Y v)) ∧
      IsDoubleNullSolution 2 Λ (centreTriangle t₀ (t₀ + (η + ε)))
        (fun q => Real.exp (toNullField Y.2.1 q)) (toNullField Y.1) (toNullField Y.2.2) ∧
      DoubleNull.HasRegularCentreOn Λ (centreTriangle t₀ (t₀ + (η + ε))) centerLine
        (fun q => Real.exp (toNullField Y.2.1 q)) (toNullField Y.1) ∧
      zTwo α (deltaJ t₀ (η + ε)) Y < ⊤ ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ (η + ε)) ∧
      BddAbove (fieldCkSet 2 (deltaJ t₀ (η + ε)) Y.2.2) ∧
      BddAbove (fieldHolderSet 2 (α - 1 / 2) (deltaJ t₀ (η + ε)) Y.2.2) ∧
      BddAbove (fieldWeightedSet 2 α (deltaJ t₀ (η + ε)) Y.2.2) ∧
      (∀ (H : ℝ → ℝ) (Z : Triple), Z ∈ classUJ Λ H t₀ (η + ε) →
        (∀ v ∈ Icc t₀ (t₀ + (η + ε)),
          Z.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ Z v)) →
        EqOn Z.1 Y.1 (deltaJ t₀ (η + ε)) ∧
        EqOn Z.2.1 Y.2.1 (deltaJ t₀ (η + ε)) ∧
        EqOn Z.2.2 Y.2.2 (deltaJ t₀ (η + ε))) ∧
      (∀ (O r φ : ℝ × ℝ → ℝ),
        IsDoubleNullSolution 2 Λ (centreTriangle t₀ (t₀ + (η + ε))) O r φ →
        DoubleNull.HasRegularCentreOn Λ (centreTriangle t₀ (t₀ + (η + ε))) centerLine O r →
        (∀ t ∈ Icc t₀ (t₀ + (η + ε)),
          partialV (centreTriangle t₀ (t₀ + (η + ε))) r (t, t) = 1 / 2) →
        (∀ t ∈ Icc t₀ (t₀ + (η + ε)), O (t, t) = 1) →
        (∀ v ∈ Icc t₀ (t₀ + (η + ε)), φ (t₀, v) = ψ (r (t₀, v))) →
        EqOn r (toNullField Y.1) (centreTriangle t₀ (t₀ + (η + ε))) ∧
        EqOn O (fun p => Real.exp (toNullField Y.2.1 p)) (centreTriangle t₀ (t₀ + (η + ε))) ∧
        EqOn φ (toNullField Y.2.2) (centreTriangle t₀ (t₀ + (η + ε)))) := by
  obtain ⟨ε, G, Y, hε, heps, hG, hpin, hY, heq, hdata, hsol, hz, hCont, hb₁, hb₂, hb₃⟩ :=
    ctxVc_existence hΛ hα hη hF hX hψ hψM hcone hgap hsmall
  refine ⟨ε, G, Y, hε, heps, hG, hpin, hY, heq, hdata, hsol,
    classUJ_regularCentre hΛ (by linarith : 0 < η + ε) hY,
    hz, hCont, hb₁, hb₂, hb₃, ?_, ?_⟩
  · intro H Z hZ hdZ
    exact ctxVc_classUJ_unique hΛ (by linarith : 0 < η + ε) hZ hY hdZ hdata
  · intro O r φ hs hc hn hO hd
    exact ctxVc_frozenUniqueness hΛ (by linarith : 0 < η + ε) hY hdata hs hc hn hO hd

end CriticalCollapse.Core239
