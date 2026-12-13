module

public import CriticalCollapse.Proofs.Prio9.ReferencePreparation
public import CriticalCollapse.Proofs.Prio9.MixedUniqueness

@[expose] public section
namespace CriticalCollapse.Prio9
open Set CentreExt Bnc181
open scoped ContDiff

/-- Graph node BN-07, interval datum preparation: construct the C4 representative and the actual normalized
C3 reference from ONLY the source one-sided smooth datum. Every original
within-interval derivative through order four is identified with the
representative's derivative, including at the vertex. -/
theorem bn07_intervalReference {Λ c L : ℝ} (hΛ : Λ < 0) (hL : 0 < L)
    {a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a (Icc (c-L) c)) :
    ∃ A : ℝ → ℝ, ContDiff ℝ 4 A ∧ EqOn A a (Icc (c-L) c) ∧
      (∀ j ≤ 4, ∀ t ∈ Icc (c-L) c,
        iteratedDerivWithin j a (Icc (c-L) c) t=iteratedDeriv j A t) ∧
    ∃ η : ℝ, 0 < η ∧ η ≤ L ∧ ∃ r w φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (centreTriangle (c-η) (c+η))
        (fun p => Real.exp (w p)) r φ ∧
      HasCenterData (centreTriangle (c-η) (c+η)) A
        (fun p => Real.exp (w p)) r φ ∧
      (∀ p ∈ centreTriangle (c-η) (c+η), (p.2-p.1)/4 ≤ r p) := by
  obtain ⟨A,hA,he⟩ := bn07_finiteDatumExtension (by linarith : c-L < c) 4
    (ha.of_le (by simp))
  refine ⟨A,hA,he,?_,bn07_referenceOfRepresentative hΛ hL hA⟩
  intro j hj t ht
  rw [iteratedDerivWithin_congr he.symm ht]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
    (hA.of_le (by exact_mod_cast hj)).contDiffAt ht

/-- Graph node BN-07, source endpoint convention: full frozen centre data for a differentiable representative
give ALL original datum/normalization clauses with within-source-interval
derivatives. This proves the change of representative explicitly; it does
not claim frozen HasCenterData for a potentially nondifferentiable raw a. -/
theorem bn07_centerDataWithin_source {b c : ℝ} (hbc : b < c)
    {a A : ℝ → ℝ} (hA : Differentiable ℝ A) (he : EqOn A a (Icc b c))
    {D : Set (ℝ × ℝ)} {W r φ : ℝ × ℝ → ℝ}
    (hm : ∀ p ∈ D, p.1=p.2 → p.1 ∈ Icc b c)
    (hd : HasCenterData D A W r φ) :
    (∀ p ∈ D, 0 ≤ r p ∧ (r p=0 ↔ p ∈ centerLine)) ∧
    ∀ p ∈ D, p.1=p.2 →
      partialV D r p=1/2 ∧ φ p=a p.1 ∧
      partialU D φ p=derivWithin a (Icc b c) p.1/2 ∧
      partialV D φ p=derivWithin a (Icc b c) p.1/2 ∧
      W p=1 ∧ partialU D W p=0 ∧ partialV D W p=0 := by
  refine ⟨hd.1,?_⟩
  intro p hp hdiag
  have ht := hm p hp hdiag
  have hder : derivWithin a (Icc b c) p.1=deriv A p.1 := by
    rw [derivWithin_congr he.symm (he ht).symm]
    exact (hA p.1).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hbc _ ht)
  obtain ⟨rv,pv,pu,pw,w0,wu,wv⟩ := hd.2 p hp hdiag
  exact ⟨rv,pv.trans (he ht),by rwa [hder],by rwa [hder],w0,wu,wv⟩

/-- Graph node BN-07, comparison-class representative identification
: the source centre clauses with within-interval
derivatives imply the frozen carrier for the constructed representative.
Thus C2 uniqueness does not require the raw datum to be globally smooth. -/
theorem bn07_centerDataWithin_toRepresentative {b c : ℝ} (hbc : b < c)
    {a A : ℝ → ℝ} (hA : Differentiable ℝ A) (he : EqOn A a (Icc b c))
    {D : Set (ℝ × ℝ)} {W r φ : ℝ × ℝ → ℝ}
    (hm : ∀ p ∈ D, p.1=p.2 → p.1 ∈ Icc b c)
    (hd : (∀ p ∈ D, 0 ≤ r p ∧ (r p=0 ↔ p ∈ centerLine)) ∧
      ∀ p ∈ D, p.1=p.2 →
        partialV D r p=1/2 ∧ φ p=a p.1 ∧
        partialU D φ p=derivWithin a (Icc b c) p.1/2 ∧
        partialV D φ p=derivWithin a (Icc b c) p.1/2 ∧
        W p=1 ∧ partialU D W p=0 ∧ partialV D W p=0) :
    HasCenterData D A W r φ := by
  refine ⟨hd.1,?_⟩
  intro p hp hdiag
  have ht := hm p hp hdiag
  have hder : derivWithin a (Icc b c) p.1=deriv A p.1 := by
    rw [derivWithin_congr he.symm (he ht).symm]
    exact (hA p.1).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hbc _ ht)
  obtain ⟨rv,pv,pu,pw,w0,wu,wv⟩ := hd.2 p hp hdiag
  exact ⟨rv,pv.trans (he ht).symm,by rwa [← hder],by rwa [← hder],w0,wu,wv⟩

end CriticalCollapse.Prio9
