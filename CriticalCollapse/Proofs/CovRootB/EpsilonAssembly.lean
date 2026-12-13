module

public import CriticalCollapse.Proofs.CovRootB.Epsilon
public import CriticalCollapse.Proofs.R1fu287.Main

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-EPS. The R1F-U
choice has positive size strictly less than one. -/
theorem covEps_r1fThreshold {Λ c : ℝ} (hΛ : Λ < 0)
    (hc₁ : 3 / 4 ≤ c^2) (hc₂ : c^2 < 1) :
    0 < R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂ ∧
      R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂ < 1 := by
  have h := R1fu287.r1fU Λ hΛ c hc₁ hc₂
  have hUF := R1fu287.r1fUFOf_props h.1 h.2.1
  exact ⟨hUF.1, hUF.2.2.1⟩

/-- Graph node COV-EPS (COVERING L.185–200, R1F-U amendment): at the
fixed cone use the prescribed seven-term minimum and the actual landed U_F.
Every parameter in the chosen interval lies after the cone, satisfies both
radial-margin restrictions, and has |u_epsilon| < U_F. All elementary
threshold positivity and the U_F input are discharged internally. -/
theorem covEps_atCone_of_inputs {Λ c u kappa Vsharp Vflat Cd Cc eta epsStar epsMG : ℝ}
    (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ) (rhoStar : ℝ)
    (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c^2) (hc₂ : c^2 < 1)
    (hu : -1 < u) (hu0 : u < 0) (hkappa : 0 < kappa)
    (hsharp : 0 < Vsharp) (hflat : 0 < Vflat) (hCd : 0 < Cd) (hCc : 0 < Cc)
    (hBN05 : 0 < epsStar) (hMG_APP : 0 < epsMG) :
    let UF := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    let eps2 := kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd)
    let eps3 := kappa * Vflat * |u| ^ eta / (8 * Cc)
    let epsF := 1 / Real.logb 2 (1 / UF)
    let e := epsilon (Elem.eps1 u) eps2 eps3 epsStar epsMG epsF
    0 < e ∧ e ≤ 1 / 2 ∧ e ≤ Elem.eps1 u ∧ e ≤ eps2 ∧ e ≤ eps3 ∧
    e ≤ epsStar ∧ e ≤ epsMG ∧ e ≤ epsF ∧
    (∀ lam ∈ Ioo (-e) 0,
      family negativeDatum phiZero rhoStar lam = negativeDatum (-lam)) ∧
    family negativeDatum phiZero rhoStar 0 = phiZero ∧
    (∀ lam : ℝ, 0 ≤ lam → family negativeDatum phiZero rhoStar lam =
      BpTheta2.family phiZero rhoStar lam) ∧
    ∀ ep ∈ Ioo 0 e,
      ep < 1 / 2 ∧ u < Elem.uEps ep ∧ Elem.uEps ep < 0 ∧
      |Elem.uEps ep| < UF ∧ ep < eps2 ∧ ep < eps3 ∧ ep < epsStar ∧ ep < epsMG := by
  dsimp only
  let UF := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
  obtain ⟨hUF, hUF1⟩ := covEps_r1fThreshold hΛ hc₁ hc₂
  obtain ⟨h1, h2, h3, hF⟩ := covEps_thresholds hu hu0 hUF hUF1 hkappa hsharp hflat hCd hCc
  have h := covEps_of_inputs negativeDatum phiZero h1 h2 h3 hBN05 hMG_APP hF
    (rhoStar := rhoStar)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2, ?_⟩
  intro ep hep
  have hcone := (Elem.bn01_between_iff hu0 hu hep.1).mpr (hep.2.trans_le h.2.2.1)
  have hnegativeUF : -UF < 0 := neg_neg_of_pos hUF
  have hUFcone := (Elem.bn01_between_iff hnegativeUF (by linarith : -1 < -UF) hep.1).mpr
    (by simpa [Elem.eps1, abs_neg, abs_of_pos hUF] using
      hep.2.trans_le h.2.2.2.2.2.2.2.1)
  have hsmallUF : |Elem.uEps ep| < UF := by
    rw [abs_of_neg hcone.2]
    linarith [hUFcone.1]
  exact ⟨hep.2.trans_le h.2.1, hcone.1, hcone.2, hsmallUF,
    hep.2.trans_le h.2.2.2.1, hep.2.trans_le h.2.2.2.2.1,
    hep.2.trans_le h.2.2.2.2.2.1, hep.2.trans_le h.2.2.2.2.2.2.1⟩

end CriticalCollapse.CovRootB
