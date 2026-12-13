module

public import CriticalCollapse.Proofs.RrChainE.RegionIConsumerWeights
public import CriticalCollapse.Proofs.RrChainA.AnomalyUpper
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set NCData Elem Rrx294 RrChainA Ri211 DoubleNull GammaCe

/-- RR-F1-RI I-1, I-2 and I-4 (RR-F1-DOWNSTREAM §§0,2.1–2.2).
On the actual solution-data carrier, instantiate both cross-term
comparisons with the prescribed signed anomaly and the frozen radius
and lapse jets. The two anomaly upper bounds come from the background
cone by monotonicity of the perturbed matching curve. The remaining local
inputs are the crude renormalized lapse slope and the C1 radius rows. -/
theorem rrF1RI_actualConsumerWeights {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ U > 0, U ≤ 1 ∧ ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ c uIn eps : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn < 0 → |uIn| ≤ U → 0 < eps → eps ≤ 1/16 →
      ∀ D : NonCollapsingSolutionData (uEps eps) (vCurveEps c Λ eps (uEps eps)) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      D.domainEps = regionIEps uIn (uEps eps) c Λ eps →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      ∀ p ∈ D.domainEps,
      let a := uEps eps
      let b₁ := partialV D.domain D.radius (a,p.2)
      let b₂ := partialV D.domain (partialV D.domain D.radius) (a,p.2)
      let b₃ := partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,p.2)
      let h₁ := if a < p.2 then eps*(2-eps)*(b₂/b₁) else 0
      let h₂ := if a < p.2 then eps*(2-eps)*(b₃/b₁-(b₂/b₁)^2) else 0
      let ℓ := partialV D.domainEps (fun q => Real.log (D.OmegaEpsSq q)) p-h₁
      let rv := partialV D.domainEps D.radiusEps p
      let rvv := partialV D.domainEps (partialV D.domainEps D.radiusEps) p
      |ℓ| ≤ B*|p.2|⁻¹ → D.radiusEps p ≤ |p.1| →
      |rv| ≤ B → |rvv| ≤ B*D.radiusEps p*(|p.1|/|p.2|)^((cEps c eps)^2+1) →
      |h₁| ≤ C₁*eps*|a|^(2-c^2*(c^2+1))*|p.2|⁻¹ ∧
      |h₂+2*h₁*ℓ+h₁^2| ≤ C₁*eps*|a|^(2-c^2*(c^2+1))*|p.2|^(-2 : ℝ) ∧
      |rv*h₂+rvv*h₁| ≤ C₂*eps*|p.1|^((cEps c eps)^2+2)*|p.2|^((-(cEps c eps)^2-2) : ℝ) := by
  obtain ⟨A,hA,U,hU,hU1,hAnomaly⟩ := rrF1H_upperBounds hn hΛ
  obtain ⟨C₁,hC₁,hLapse⟩ := rrF1RI_crudeLapseWeights hn hΛ hA.le hB
  obtain ⟨C₂,hC₂,hRadius⟩ := rrF1RI_crudeRadiusWeight hn hΛ hA.le hB
  refine ⟨U,hU,hU1,C₁,hC₁,C₂,hC₂,?_⟩
  intro c uIn eps hc huIn huCut he he16 D hD hDE hCenter p hp
    a b₁ b₂ b₃ h₁ h₂ ℓ rv rvv hℓ hr hrv hrvv
  have hpE : p ∈ regionIEps uIn (uEps eps) c Λ eps := hDE ▸ hp
  have huIn1 : -1 ≤ uIn := by
    rw [abs_of_neg huIn] at huCut
    linarith only [huCut,hU1]
  have hAnomRows :
      |h₁| ≤ A*eps*|a|^(c^2+2)*|p.2|^(-c^2-1) ∧
      |h₂| ≤ A*eps*|a|^(c^2+2)*|p.2|^(-c^2-2) := by
    by_cases hv : uEps eps < p.2
    · obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
      have hce : cEps c eps ≠ 0 := by
        have hh := (rrP_parameterShifts hc0 hc1 he.le he16).2.2.2.1
        exact sq_pos_iff.mp (by linarith only [hh])
      have ha0 := uEps_neg he
      have hp0 := hpE.2.1.trans_lt ha0
      have hAbs : |uEps eps| ≤ |p.1| := by
        rw [abs_of_neg ha0,abs_of_neg hp0]
        exact neg_le_neg hpE.2.1
      have hTop : vCurveEps c Λ eps p.1 ≤ vCurveEps c Λ eps (uEps eps) := by
        rw [rrP_curveFormula hce p.1,rrP_curveFormula hce (uEps eps)]
        exact neg_le_neg (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hAbs (by positivity))
          (rrP_curveCoefficient_pos hΛ).le)
      have hpCone : (a,p.2) ∈ regionK (c^2) (curveCoeffEps c Λ 0) uIn := by
        rw [← hD]
        exact D.cone _ ⟨hv.le,hpE.2.2.2.trans hTop⟩
      have hSol : IsDoubleNullSolution 2 Λ D.domain D.OmegaSq D.radius D.phi :=
        ⟨le_rfl,D.solution.2.1,D.solution.2.2.1.of_le (by norm_num),
          D.solution.2.2.2.1.of_le (by norm_num),D.solution.2.2.2.2.1.of_le (by norm_num),
          D.solution.2.2.2.2.2⟩
      rw [hD] at hSol hCenter
      have hh := (hAnomaly c uIn hc huIn huCut D.OmegaSq D.radius D.phi
        hSol hCenter eps ⟨he.le,he16.trans (by norm_num)⟩ (a,p.2) hpCone).2
      simpa only [h₁,h₂,b₁,b₂,b₃,a,ite_eq_left hv,hD] using hh
    · constructor
      · simp only [h₁,a,ite_eq_right hv,abs_zero]
        positivity
      · simp only [h₂,a,ite_eq_right hv,abs_zero]
        positivity
  have hL := hLapse c eps uIn hc he he16 p hpE h₁ h₂ ℓ hAnomRows.1 hAnomRows.2 hℓ
  exact ⟨hL.1,hL.2,hRadius c eps uIn hc he he16 huIn1 p hpE _ rv rvv h₁ h₂
    hr hrv hrvv hAnomRows.1 hAnomRows.2⟩

end CriticalCollapse.RrChainE
