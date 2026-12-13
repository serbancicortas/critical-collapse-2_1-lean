module

public import CriticalCollapse.Proofs.Rrx294.InitialCone
public import CriticalCollapse.Proofs.Rrx294.CommonRadius

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem Rrx294

/-- Graph node P:region-ii-epsilon-part-2-proposition#c-in-convergence
(arXiv v1 L.2819-2823; C5): the full RIIE2-CIN
conclusion on the epsilon radial image, including order zero. The
coefficient is chosen after the fixed cone and before epsilon. The strip
input is inherited through RIIE2-CIN and is not redundantly assumed again. -/
theorem regionIIEpsilonPart2_cInConvergence_of_inputs
    {wEnd : ℝ → ℝ} {r φ : ℝ → ℝ × ℝ → ℝ}
    {Dbg : Set (ℝ × ℝ)} {rbg φbg : ℝ × ℝ → ℝ}
    (RIIE2_CIN : ∃ U0 > 0, U0 ≤ 1 ∧ ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∃ epsIn > 0, epsIn < eps1 uIn ∧ ∃ C > 0,
      ∀ eps : ℝ, 0 < eps → eps ≤ epsIn →
      ∀ ρ ∈ (fun w => r eps (uIn, w)) '' (BondiConv2.fixedUSlice (strip2 uIn (uEps eps) (wEnd eps)) uIn), ∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i (fun t => sourceBondiField (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) (uIn, t))
            (BondiConv2.fixedUSlice (Gt36.bondiMap (r eps) '' (strip2 uIn (uEps eps) (wEnd eps))) uIn) ρ -
          iteratedDerivWithin i (fun t => sourceBondiField Dbg rbg φbg (uIn, t))
            (BondiConv2.fixedUSlice (Gt36.bondiMap rbg '' Dbg) uIn) ρ| ≤ C * eps) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ uIn : ℝ, -U0 ≤ uIn → uIn < 0 →
      ∃ epsIn > 0, epsIn < eps1 uIn ∧ ∃ C > 0,
      ∀ eps : ℝ, 0 < eps → eps ≤ epsIn →
      ∀ ρ ∈ (fun w => r eps (uIn, w)) '' (BondiConv2.fixedUSlice (strip2 uIn (uEps eps) (wEnd eps)) uIn), ∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i (fun t => sourceBondiField (strip2 uIn (uEps eps) (wEnd eps)) (r eps) (φ eps) (uIn, t))
            (BondiConv2.fixedUSlice (Gt36.bondiMap (r eps) '' (strip2 uIn (uEps eps) (wEnd eps))) uIn) ρ -
          iteratedDerivWithin i (fun t => sourceBondiField Dbg rbg φbg (uIn, t))
            (BondiConv2.fixedUSlice (Gt36.bondiMap rbg '' Dbg) uIn) ρ| ≤ C * eps := by
  exact RIIE2_CIN

/-- Graph node P:region-ii-epsilon-part-2-proposition#c-in-convergence,
background-side analytic step (RIIE2-CLOSE section 7; its review C5):
convert paired jets to common-radius jets on the entire epsilon image.
The background mean-value segment lies in its fixed C3 interval. No
regularity or extension of the epsilon field beyond its image is needed.
This intermediate lemma does not assert the open paired estimates. -/
theorem commonRadiusOnImage {a b B C R epsMax : ℝ}
    {fE : ℝ → ℝ → ℝ} {fB : ℝ → ℝ}
    {JE : ℝ → Set ℝ} {S : ℝ → Set ℝ}
    {rhoE rhoB : ℝ → ℝ → ℝ}
    (hab : a < b) (hfB : ContDiffOn ℝ 3 fB (Icc a b))
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ x ∈ Icc a b,
      |iteratedDerivWithin k fB (Icc a b) x| ≤ B)
    (hB0 : 0 ≤ B) (hC : 0 < C) (hR : 0 ≤ R) (hmax : epsMax ≤ 1)
    (hinterval : ∀ eps : ℝ, 0 < eps → eps ≤ epsMax → ∀ w ∈ S eps,
      rhoE eps w ∈ Icc a b ∧ rhoB eps w ∈ Icc a b)
    (hshift : ∀ eps : ℝ, 0 < eps → eps ≤ epsMax → ∀ w ∈ S eps,
      |rhoE eps w - rhoB eps w| ≤ R * eps)
    (hpaired : ∀ eps : ℝ, 0 < eps → eps ≤ epsMax → ∀ w ∈ S eps,
      ∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i (fE eps) (JE eps) (rhoE eps w) -
          (1 - eps) * iteratedDerivWithin i fB (Icc a b) (rhoB eps w)| ≤ C * eps) :
    ∃ C_in > 0, ∀ eps : ℝ, 0 < eps → eps ≤ epsMax →
      ∀ rho ∈ (rhoE eps) '' S eps, ∀ i : ℕ, i ≤ 2 →
        |iteratedDerivWithin i (fE eps) (JE eps) rho -
          iteratedDerivWithin i fB (Icc a b) rho| ≤ C_in * eps := by
  refine ⟨C + B * R + B, by positivity, ?_⟩
  intro eps he0 he1 rho hrho i hi
  obtain ⟨w, hw, rfl⟩ := hrho
  obtain ⟨hE, hBg⟩ := hinterval eps he0 he1 w hw
  exact Rrx294.regionIIEpsilonPart2_commonRadiusC2 hab hE hBg hfB hB hB0
    he0.le (he1.trans hmax) (hshift eps he0 he1 w hw)
    (hpaired eps he0 he1 w hw) i hi

end CriticalCollapse.RrChainD
