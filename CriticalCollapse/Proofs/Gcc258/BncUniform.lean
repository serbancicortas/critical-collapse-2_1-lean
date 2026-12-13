module

public import CriticalCollapse.Proofs.Gcc258.BncRadial
public import CriticalCollapse.Proofs.Gcc258.BncMetric
public import CriticalCollapse.Proofs.Gcc258.BncLipschitz

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238 Bnc255

/--: an admissible common choice of C2(M) for the
time bounds and the radial recovery estimate. It depends on M alone. -/
def bncTimeConstant (M : ℝ) : ℝ := bnc0900DerivativeConstant M+2

/--: a common admissible source constant C(M) for
the scalar and metric radial estimates, chosen before the datum. -/
def bncRadialConstant (M : ℝ) : ℝ := 16*M^3+4*M^2+2*M

/-- Graph node BNC09-01S(a,b,c): complete
analytic estimates on one centre triangle at a uniform free radius, with
explicit uniform C²/C³ datum controls A2,A3. This intermediate export
precedes specialization to the explicit logarithmic parameter family.
The conclusions are written directly in the source clause order. -/
theorem bnc0901S_uniformData {Λ A2 A3 t₀ δ : ℝ}
    (hΛ : Λ < 0) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' (4*(1+|Λ|+A2^2))) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hn2 : fC2Norm t₀ δ F ≤ A2) (hn3 : fC3Norm t₀ δ F ≤ A3)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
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
  let M := 4*(1+|Λ|+A2^2)
  have hM4 : 4 ≤ M := by dsimp [M]; nlinarith [abs_nonneg Λ,sq_nonneg A2]
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M := by
    have H := pow_le_pow_left₀ (fC2Norm_nonneg t₀ δ F) hn2 2
    dsimp [M]
    linarith
  have hC : 0 ≤ bnc0900DerivativeConstant M := (bnc0900_constants hM4).2.le
  have hT : 0 ≤ bncTimeConstant M := by unfold bncTimeConstant; linarith
  have hN3 : 0 ≤ fC3Norm t₀ δ F := ENNReal.toReal_nonneg
  have hCt : bnc0900DerivativeConstant M*fC3Norm t₀ δ F ≤ bncTimeConstant M*A3 := by
    have H := mul_le_mul_of_nonneg_left hn3 hC
    unfold bncTimeConstant
    nlinarith
  have hCt' : (bnc0900DerivativeConstant M+2)*fC3Norm t₀ δ F ≤ bncTimeConstant M*A3 :=
    mul_le_mul_of_nonneg_left hn3 hT
  have hRad : 16*M^3 ≤ bncRadialConstant M*(1+A2) := by
    have hM0 : 0 ≤ M := by linarith
    have hR : 0 ≤ bncRadialConstant M := by unfold bncRadialConstant; positivity
    have H := mul_nonneg hR hA2
    unfold bncRadialConstant at *
    nlinarith
  obtain ⟨br,bw,bf,bl⟩ := bnc0901S_ball hΛ hδ hδ14 hF hM hX
  obtain ⟨cf,cw,cr,tf,tm⟩ := bnc0901S_timeJets hΛ hδ hδ14 hF hM hX
  refine ⟨?_,bw,?_,bl,?_,?_,?_,?_,?_,cf,cw,cr⟩
  · intro p hp a b c
    rw [bnc0901S_radiusCorrection (uniqueDiffOn_deltaJ t₀ hδ) hX.1 a b c hp]
    exact br p hp a b c
  · intro p hp a b
    exact (bf p hp a b).trans (by linarith)
  · intro ρ t s ht hs
    obtain ⟨r,w,f⟩ := bnc0901S_localLipschitz hΛ hδ hδ14 hF hM hX ht hs
    have H := mul_le_mul_of_nonneg_right hCt (abs_nonneg (s-t))
    exact ⟨fun a b c => (r a b c).trans H,fun a b => (w a b).trans H,fun a b => (f a b).trans H⟩
  · intro p hp
    have H := bnc0901S_scalarRadial hΛ hδ hδ14 hF hM hX p hp
    linarith
  · intro p hp
    have H := bnc0901S_metricRadial hΛ hδ hδ14 hF hM hX p hp
    have hM0 : 0 ≤ M := by linarith
    unfold bncRadialConstant
    nlinarith [show 0 ≤ M^3 by positivity]
  · intro p hp a b
    exact (tf p hp a b).trans hCt
  · intro p hp a b c
    exact (tm p hp a b c).trans hCt

end CriticalCollapse.Gcc258
