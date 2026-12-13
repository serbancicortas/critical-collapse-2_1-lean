module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Cont180.BondiEqMain
public import CriticalCollapse.Proofs.FrontierMG.GammaUniversal
public import CriticalCollapse.Proofs.FrontierMG.Gamma
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Proofs.FrontierW80.GaugeLapse
public import CriticalCollapse.Proofs.MgEndA.GammaSource

@[expose] public section
namespace CriticalCollapse.FrontierW83

open Set Filter Topology B0 B0x287 CextO DoubleNull Elem P51x289 MgEndA
open scoped ContDiff

/-- Graph node MG-APP-MASS#gamma-asymptotics.
The actual model datum has the perturbed gamma on the full cone.
The exponential decay and endpoint relative error use constants fixed
by n and Lambda before the initial label, exterior width and background. -/
theorem mgAppMass_gammaAsymptotics (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar C : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < C ∧
    ∃ εSmall > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (B0x287.paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V₀) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V₀) r (u,b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1/2) →
    HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (B0x287.paperLapse n Ω)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
    let κ := kappaLN n (b0c n) Λ
    (∀ p ∈ regionExt uIn V₀,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V₀) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) →
    ∀ C_H : ℝ, ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
      B.domain = toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn →
      EqOn B.lapse Ω B.domain → EqOn B.radius r B.domain → EqOn B.scalar φ B.domain →
    ∀ F : ExteriorAuxiliaryFamily B V₀,
      localCkLimit 3 uIn V₀ F.lapse Ω →
      localCkLimit 4 uIn V₀ F.radius r →
      localCkLimit 3 uIn V₀ F.scalar φ →
    let γ := physicalGamma (b0P n uIn V₀) Ω r
    (∀ ε > 0, uEps ε ∈ Ico uIn 0 → ∀ V ∈ forwardConeInterval n V₀ ε,
      dataGamma (forwardRadius r V₀ ε) (forwardDatum n r φ V₀ ε) (r (uEps ε,V)) =
        (2 : ℝ) ^ (ε*(2-ε)) * (γ (uEps ε,V)) ^ ((1-ε)^2)) ∧
    (∀ ε > 0, |uEps ε| ^ (2-b0alpha n) =
      Real.exp (-((2-b0alpha n)*Real.log 4)/(2*ε))) ∧
    Tendsto (fun ε : ℝ => |uEps ε| ^ (2-b0alpha n)) (𝓝[>] 0) (𝓝 0) ∧
    (∀ ε ∈ Ioo (0 : ℝ) εSmall, uEps ε ∈ Ico uIn 0 → ∃ η₁ : ℝ,
      γ (uEps ε,V₀) = (4*(b0c n^2+2)/|Λ|) * |uEps ε|^(-2 : ℝ) * (1+η₁) ∧
      |η₁| ≤ C * |uEps ε| ^ (2-b0alpha n) ∧ |η₁| ≤ 1/100) := by
  obtain ⟨U,Vstar,C,hU,hVstar,hC,estimate⟩ :=
    FrontierMG.gammaBackgroundExterior n hn Λ hΛ
  obtain ⟨hexp,hdecay⟩ := mgAppMass_gammaDecay n hn
  have hscaled : Tendsto (fun ε : ℝ => C * |uEps ε| ^ (2-b0alpha n))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hdecay.const_mul C
  obtain ⟨εSmall,hSmall,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hscaled.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/100)))
  refine ⟨U,Vstar,C,hU,hVstar,hC,εSmall,hSmall,?_⟩
  intro uIn hu V₀ hV₀ Ω r φ hBG hCenter κ hExt CH B hD hΩ hr hφ F hOL hRL hFL γ
  refine ⟨?_,hexp,hdecay,?_⟩
  · intro ε hε hεu V hV
    rw [mgAppMass_gammaModel,
      mgAppMass_backgroundGamma_of_inputs hn hΛ hu.2 hV₀.1 hBG hExt hε hεu V hV]
    rfl
  · intro ε hε hεu
    obtain ⟨_,η₁,_,_,hγ,hη⟩ :=
      estimate uIn hu V₀ hV₀ Ω r φ hBG.1 hCenter CH B hD hΩ hr hφ F hOL hRL hFL
        (uEps ε) hεu V₀ ⟨hV₀.1.le,le_rfl⟩
    exact ⟨η₁,hγ,hη,hη.trans (hsmall hε).le⟩

end CriticalCollapse.FrontierW83
