module

public import CriticalCollapse.Proofs.RrChainA.WholeConeWeights
public import CriticalCollapse.Proofs.RrChainA.SourceCurveUniform

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Elem GammaCe Rrx294

/-- Graph node RR-65-1 (arXiv v1 L.2362,L2636): the source epsilon
seam in the original chart is the inverse image of its V-coordinate. -/
theorem rr651_inverseSeam {n : ℕ} (hn : 1 ≤ n) {c Λ eps : ℝ}
    (hseam : epsilonSeam c Λ eps < 0) :
    epsilonSeam c Λ eps = inverseOutgoingChart n (epsilonVSeam n c Λ eps) := by
  rw [inverseOutgoingChart_eq_b0vOfV]
  unfold B0.b0vOfV epsilonVSeam
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _)]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have he : (1/(2*(n : ℝ)))*(2*(n : ℝ)) = 1 := by field_simp
  rw [he,Real.rpow_one,abs_of_neg hseam,neg_neg]

/-- Graph node RR-65-1 (P63-65-RERUNS L404–415): both actual
background outgoing weights on the whole source epsilon cone, including
the Region I overlap and V=0. The source curve data, their common constant,
the full C0-II comparisons and all derivative chart matches are derived
internally. Only the actual background solution/centre datum and its two
undifferentiated source chart identities remain as source inputs. -/
theorem rr651_sourceOutgoingWeights (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ A ≥ (1 : ℝ), ∀ c : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ eps : ℝ, 0 < eps → uIn ≤ uEps eps → ∀ V0 : ℝ, 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      ∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0,
        (A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
          2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ∧
         2*|uEps eps|^(c^2)/(E.OmegaSq (uEps eps,V)/partialV E.domain E.radius (uEps eps,V)) ≤
          2*A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1))) ∧
        (A⁻¹*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1)) ≤
          partialV E.domain E.radius (uEps eps,V) ∧
         partialV E.domain E.radius (uEps eps,V) ≤
          A*(|uEps eps|^(c^2+2)+|V|^(2*(n : ℝ)-1))) := by
  obtain ⟨Ac,hAc,UC,hUC,HC⟩ := rr651_uniformCurveData n hn Λ hΛ
  obtain ⟨UW,hUW,A,hA,HW⟩ := rr651_wholeConeWeights n hn Λ hΛ Ac hAc
  obtain ⟨UR,hUR,HR⟩ := Rii283.regionI_solution_of_extension n hn Λ hΛ
  let U := min 1 (min UC (min UW UR))
  have hU : 0 < U := lt_min (by norm_num) (lt_min hUC (lt_min hUW hUR))
  refine ⟨U,hU,min_le_left _ _,A,hA,?_⟩
  intro c hc uIn huIn eps heps hu V0 hV0 D E S hSol hData hradius hlapse
  have hUC' : U ≤ UC := (min_le_right _ _).trans (min_le_left _ _)
  have hUW' : U ≤ UW := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUR' : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith only [huIn.1,hUC'],huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨by linarith only [huIn.1,hUW'],huIn.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huIn.1,hUR'],huIn.2⟩
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hRID : regionI c Λ uIn ⊆ S := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt
      (Riixi300.xi_vCurve_neg_of_neg hcB.2.2 hΛ hp.2.1)⟩
  have hRI := HR c hc uIn huR S D.OmegaSq D.radius D.phi hRID hSol
  have hRIData := RiiOwnerB.centerData_restrict hSol hRI.2.1 hRID hData
  have hCurve := HC c hc uIn huC D.OmegaSq D.radius D.phi hRI hRIData
  exact HW c hc uIn huW eps heps hu (epsilonSeam c Λ eps) (epsilonVSeam n c Λ eps)
    V0 (rrP_actualVSeamUnit D E heps).1 hV0 D E (rr651_inverseSeam (by omega : 1 ≤ n) E.hvC.2)
    hSol hData hCurve hradius hlapse

end CriticalCollapse.RrChainA
