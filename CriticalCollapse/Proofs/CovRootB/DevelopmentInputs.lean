module

public import CriticalCollapse.Proofs.CovRootB.NegativeAssembly
public import CriticalCollapse.Proofs.CovRootB.ThresholdRestriction
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Filter Topology

/-- Graph nodes COV-CUT0 and COV-ROOT#family-regularity (COVERING
L.235, L.339): a classical development already gives classical area-radius
regularity of its initial datum, including the endpoints. -/
theorem covRoot_datumRegularity {k : ℕ} {Λ rIn : ℝ} {phiZero : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {O r psi : ℝ × ℝ → ℝ}
    (hB0_DEV : IsDevelopment k Λ rIn phiZero D O r psi) :
    ContDiffOn ℝ k phiZero (Icc 0 rIn) := by
  have hm : MapsTo (fun x : ℝ => ((0, 2 * x) : ℝ × ℝ)) (Icc 0 rIn) D := by
    intro x hx
    apply hB0_DEV.2.2.2.2.1
    exact ⟨rfl, by linarith [hx.1], by linarith [hx.2]⟩
  have hpath : ContDiffOn ℝ k (fun x : ℝ => ((0, 2 * x) : ℝ × ℝ)) (Icc 0 rIn) := by
    fun_prop
  have hs : ContDiffOn ℝ k (fun x => psi (0, 2 * x)) (Icc 0 rIn) :=
    hB0_DEV.2.2.2.2.2.1.2.2.2.2.1.comp hpath hm
  apply hs.congr
  intro x hx
  have hd := (hB0_DEV.2.2.2.2.2.2.2.2 (0, 2 * x)
    ⟨rfl, by linarith [hx.1], by linarith [hx.2]⟩).2
  simpa using hd.symm

/-- Graph node COV-ROOT#exist-maximal (COVERING L.341): landed GT-21
maximalizes the zero development directly, so this conclusion requires
neither the centre profile nor a separate zero maximality premise. -/
theorem covRoot_existMaximal_fromBranchDevelopments_of_inputs
    {Λ rIn eps : ℝ} {phi : ℝ → ℝ → ℝ}
    (hB0_DEV : ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsDevelopment 3 Λ rIn (phi 0) D O r psi)
    (hBN12 : ∀ lam ∈ Ioo (-eps) 0, ∃ O r psi : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (phi lam) (domainOfDependence rIn) O r psi)
    (hBP_EXIST_lam : ∀ lam ∈ Ioo 0 eps,
      ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn (phi lam) D O r psi) :
    ∀ lam ∈ Ioo (-eps) eps,
      ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi := by
  have hm := (GtChain176.gt21 hB0_DEV).2.1.1
  exact covRoot_existMaximal_fromDevelopments_of_inputs ⟨_, _, _, _, hm⟩ hBN12 hBP_EXIST_lam

/-- Graph node COV-ROOT#family-regularity (COVERING L.196–198): the BN
regularity conclusion includes lambda=0, giving the shared datum's C3
regularity without a separate B0-DATA premise. -/
theorem covRoot_zeroRegularity_fromNegative {eps rIn rhoStar : ℝ}
    {negativeDatum : ℝ → ℝ → ℝ} {phiZero : ℝ → ℝ} (heps : 0 < eps)
    (hBN_REG : ∀ lam ∈ Ioc (-eps) 0,
      ContDiffOn ℝ 3 (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn)) :
    ContDiffOn ℝ 3 phiZero (Icc 0 rIn) := by
  have h := hBN_REG 0 ⟨by linarith, le_rfl⟩
  have heq : family negativeDatum phiZero rhoStar 0 = phiZero := by
    funext x
    simp [family, BpTheta2.family]
  rw [heq] at h
  exact h

/-- Graph node COV-ROOT#family-regularity (COVERING L.196–198, L.339):
join both branches using only BN's regularity at and below zero and the
source positive cutoff. BP regularity and zero data regularity are derived. -/
theorem covRoot_familyRegularity_fromBN_of_inputs
    {eps rIn rhoStar : ℝ} (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ)
    (heps : 0 < eps) (hrho : 0 < rhoStar) (hcut : rhoStar < rIn)
    (hBN_REG :
      (∀ lam ∈ Ioc (-eps) 0,
        ContDiffOn ℝ 3 (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-eps) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
        |iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn) x| ≤ M) ∧
      ∀ k ≤ 2, ∀ lam₀ ∈ Ioc (-eps) 0,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn))
          (iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam₀) (Icc 0 rIn))
          (𝓝[Ioc (-eps) 0] lam₀) (Icc 0 rIn)) :
    DataFamilyRegularity eps rIn (family negativeDatum phiZero rhoStar) := by
  exact covRoot_familyRegularity_fromNegative_of_inputs negativeDatum phiZero heps hrho hcut
    (covRoot_zeroRegularity_fromNegative heps hBN_REG.1) hBN_REG

/-- Graph nodes COV-EPS and COV-ROOT#family-regularity (COVERING
L.185–200, L.339): the common epsilon and full two-sided regularity need
no separate B0-DATA premise, since BN already includes the zero member. -/
theorem covRoot_familyRegularity_commonThreshold_fromBN_of_inputs
    {Λ c u kappa Vsharp Vflat Cd Cc eta epsStar epsMG rIn rhoStar : ℝ}
    (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ)
    (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c^2) (hc₂ : c^2 < 1)
    (hu : -1 < u) (hu0 : u < 0) (hkappa : 0 < kappa)
    (hsharp : 0 < Vsharp) (hflat : 0 < Vflat) (hCd : 0 < Cd) (hCc : 0 < Cc)
    (hBN05 : 0 < epsStar) (hMG_APP : 0 < epsMG)
    (hrho : 0 < rhoStar) (hcut : rhoStar < rIn)
    (hBN_REG :
      (∀ lam ∈ Ioc (-epsStar) 0,
        ContDiffOn ℝ 3 (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-epsStar) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
        |iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam)
          (Icc 0 rIn) x| ≤ M) ∧
      ∀ k ≤ 2, ∀ lam₀ ∈ Ioc (-epsStar) 0,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam)
            (Icc 0 rIn))
          (iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam₀) (Icc 0 rIn))
          (𝓝[Ioc (-epsStar) 0] lam₀) (Icc 0 rIn)) :
    let UF := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    let e := epsilon (Elem.eps1 u)
      (kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
      (kappa * Vflat * |u| ^ eta / (8 * Cc)) epsStar epsMG
      (1 / Real.logb 2 (1 / UF))
    0 < e ∧ e ≤ epsStar ∧
      DataFamilyRegularity e rIn (family negativeDatum phiZero rhoStar) := by
  exact covRoot_familyRegularity_atCommonThreshold_of_inputs negativeDatum phiZero
    hΛ hc₁ hc₂ hu hu0 hkappa hsharp hflat hCd hCc hBN05 hMG_APP hrho hcut
    (covRoot_zeroRegularity_fromNegative hBN05 hBN_REG.1) hBN_REG

end CriticalCollapse.CovRootB
