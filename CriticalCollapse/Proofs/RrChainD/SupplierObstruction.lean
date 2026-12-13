module

public import CriticalCollapse.Proofs.RrChainC.SupplierDomainGeneral

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294

/-- Source-route obstruction for STRIP2-G/STRIP2-J (STRIP2-CLOSE
section 3.1 versus P63-65-RERUNS P4(ii)): for every source integer n>=4
and every negative cosmological constant, one uniform positive epsilon
cutoff leaves a nonempty outgoing Region I interval outside the closure
of the proposed Region II supplier. This does not assert that the final
pointwise estimates are false. -/
theorem strip2G_templateSupplierGap {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ epsCut > 0, epsCut ≤ 1/16 ∧
      ∀ c eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsCut →
      ∀ uIn : ℝ, uIn ≤ uEps eps → uEps eps ≤ epsilonSeam c Λ eps →
      (Ico (epsilonSeam c Λ eps) (vCurveEps c Λ 0 (uEps eps))).Nonempty ∧
      ∀ v ∈ Ico (epsilonSeam c Λ eps) (vCurveEps c Λ 0 (uEps eps)),
        (uEps eps,v) ∈ regionI c Λ uIn ∧
        (uEps eps,v) ∉ closure (regionII c Λ uIn) := by
  let epsCut := min (1/16 : ℝ) (1/(16*(1+|Real.log (|Λ|)/Real.log 4|)))
  have hCut : 0 < epsCut := by dsimp [epsCut]; positivity
  refine ⟨epsCut,hCut,min_le_left _ _,?_⟩
  intro c eps hc he0 he uIn huIn hcentre
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hc0 : (7/8 : ℝ) ≤ c^2 := by
    rw [hc]
    apply (le_div_iff₀ (by positivity : 0 < 2*(n : ℝ))).mpr
    linarith only [hnR]
  have hc1 : c^2 < 1 := by
    rw [hc]
    apply (div_lt_iff₀ (by positivity : 0 < 2*(n : ℝ))).mpr
    linarith
  exact RrChainC.strip2Dt_supplierMissingInterval hΛ hc0 hc1 he0
    (he.trans (min_le_left _ _)) (he.trans (min_le_right _ _)) huIn hcentre

end CriticalCollapse.RrChainD
