module

public import CriticalCollapse.Proofs.Gcc258.BncUniform
public import CriticalCollapse.Proofs.Gcc258.LogData

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238 Bnc255

/--: the explicit compact-family free radius M_J. -/
noncomputable def bncFamilyRadius (c Λ εa : ℝ) : ℝ :=
  4*(1+|Λ|+(bncA2 c εa)^2)

/--: the source left-strip width, including the
short-side bound u_epsilon_b-u_in. -/
noncomputable def bncLeftWidth (c Λ uIn εa εb : ℝ) : ℝ :=
  min (delta14' (bncFamilyRadius c Λ εa)) (Elem.uEps εb-uIn)

/-- Graph node BNC09-01S, explicit
small-parameter specialization: all source clauses (a,b,c) on every
admissible centre triangle, with the prescribed A2,A3,M_J,delta_L.
The epsilon_b<=1 binder is visible and is not promoted to an unamended
full-node export. The separate chaining theorem handles successive
triangles. No pre-assumed solution bound occurs in this statement. -/
theorem bnc0901S_smallParameters {c Λ εa εb ε uIn t₀ δ : ℝ}
    (hc : 0 ≤ c) (hΛ : Λ < 0) (hεa : 0 < εa) (hε : ε ∈ Icc εa εb)
    (hεb : εb ≤ 1) (huIn : |uIn| < 1)
    (hδ : 0 < δ) (ht₀ : uIn ≤ t₀) (htop : t₀+δ ≤ Elem.uEps ε/2)
    (hwidth : δ ≤ bncLeftWidth c Λ uIn εa εb)
    {X : Triple} (hX : X ∈ classUJ Λ (bncCentreDatum c ε) t₀ δ) :
    let A2 := bncA2 c εa
    let A3 := bncA3 c εa
    let M := 4*(1+|Λ|+A2^2)
    let Kt := bncTimeConstant M*A3
    (∀ p ∈ deltaJ t₀ δ, ∀ a b c : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b
        (pd (deltaJ t₀ δ) c (fun q => X.1 q-q.1))) p| ≤ M) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ a b : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.1) p| ≤ M) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ a b : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.2) p| ≤ 1+A2) ∧
    (∀ p ∈ deltaJ t₀ δ, p.1/2 ≤ X.1 p) ∧
    (∀ ρ t s : ℝ, (ρ,t) ∈ deltaJ t₀ δ → (ρ,s) ∈ deltaJ t₀ δ →
      (∀ a b c : Bool,
        |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (pd (deltaJ t₀ δ) c X.1)) (ρ,s)-
          pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (pd (deltaJ t₀ δ) c X.1)) (ρ,t)| ≤ Kt*|s-t|) ∧
      (∀ a b : Bool,
        |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.1) (ρ,s)-
          pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.1) (ρ,t)| ≤ Kt*|s-t|) ∧
      (∀ a b : Bool,
        |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.2) (ρ,s)-
          pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b X.2.2) (ρ,t)| ≤ Kt*|s-t|)) ∧
    (∀ p ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.2)) p| ≤
        2*(Kt+bncRadialConstant M*(1+A2))) ∧
    (∀ p ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.1)) p|+
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ)
        (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1))) p| ≤ 2*Kt+bncRadialConstant M) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ a b : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (partialV (deltaJ t₀ δ) X.2.2)) p| ≤ Kt) ∧
    (∀ p ∈ deltaJ t₀ δ, ∀ a b c : Bool,
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b (partialV (deltaJ t₀ δ) X.2.1)) p|+
      |pd (deltaJ t₀ δ) a (pd (deltaJ t₀ δ) b
        (pd (deltaJ t₀ δ) c (partialV (deltaJ t₀ δ) X.1))) p| ≤ Kt) ∧
    ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) := by
  obtain ⟨hF,hn2,hn3⟩ := bnc0901S_datumBounds_smallParameters hc hεa hε.1
    (hε.2.trans hεb) huIn hδ ht₀ htop
  have hA2 : 0 ≤ bncA2 c εa := (fC2Norm_nonneg t₀ δ (bncCentreDatum c ε)).trans hn2
  have hA3 : 0 ≤ bncA3 c εa := (show 0 ≤ fC3Norm t₀ δ (bncCentreDatum c ε) from ENNReal.toReal_nonneg).trans hn3
  exact bnc0901S_uniformData hΛ hA2 hA3 hδ (hwidth.trans (min_le_left _ _)) hF hn2 hn3 hX

end CriticalCollapse.Gcc258
