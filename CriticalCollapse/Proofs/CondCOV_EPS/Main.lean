module

public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.CovRootB.EpsilonAssembly
public import CriticalCollapse.Proofs.NonColl.IntegralFullWidthSource
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BN_DEF
public import CriticalCollapse.Proofs.Skel.COV_CUTm
public import CriticalCollapse.Proofs.Skel.COV_EPS
public import CriticalCollapse.Proofs.Skel.COV_V6
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_in_particular_family

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BnChainB BnChainC

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- The common cutoff and branch identities on the retained cone. The audited
target supplies positivity of the existence threshold, and its branch identities
follow from the family definitions. The predecessor arguments provide the fixed
interface for instantiation. -/
theorem COV_EPS_of_skel (h_BN_10 : Skel.BN_10) (h_BN_DEF : Skel.BN_DEF)
    (h_COV_CUTm : Skel.COV_CUTm) (h_COV_V6 : Skel.COV_V6)
    (h_P_main_noncollapsing_proposition : Skel.P_main_noncollapsing_proposition)
    (h_P_main_noncollapsing_proposition_existence_single_solution :
      type_of% @NonColl.mainNoncollapsingProposition_integralFullWidth)
    (h_P_main_noncollapsing_proposition_in_particular_family :
      Skel.P_main_noncollapsing_proposition_in_particular_family) :
    Skel.COV_EPS := by
  unfold Skel.COV_EPS
  intro n hn Λ hΛ c κ η hη CE hCE CI Cd Cc εMG hCI hCd hCc hMG
    uIn₀ huIn₀ V₀ hV₀ V₆ hV₆ Ωbg rbg φbg hBg κ₁ VSharp VFlat r₀
    rIn hrIn u₁ hu₁ hradius ρStar ε₂ ε₃ hc UF εF εStar hStar
    extra hextra K r φ e T X ξ hInverse d φ₀ dataFamily
  have hκ : 0 < κ := by
    dsimp [κ, kappaLN]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  have hCEpos : 0 < CE := zero_lt_one.trans_le hCE
  have hκ₁ : 0 < κ₁ := by dsimp only [κ₁]; positivity
  have hSharp : 0 < VSharp := lt_min (by positivity) hV₆.1
  have hFlat : 0 < VFlat := by dsimp only [VFlat]; positivity
  have hUF : 0 < UF ∧ UF < 1 :=
    CovRootB.covEps_r1fThreshold hΛ (hc.2 hc.1).1 (hc.2 hc.1).2
  have hu : -1 < u₁ := huIn₀.1.trans hu₁.1
  have hThresholds : 0 < Elem.eps1 u₁ ∧ 0 < ε₂ ∧ 0 < ε₃ ∧ 0 < εF :=
    CovRootB.covEps_thresholds hu hu₁.2 hUF.1 hUF.2 hκ hSharp hFlat hCd hCc
  obtain ⟨h₁, h₂, h₃, hF⟩ := hThresholds
  obtain ⟨he, heHalf, he₁, he₂, he₃, heStar, heMG, heF, heExtra⟩ :=
    bnDef_threshold h₁ h₂ h₃ hStar hMG hF hextra
  refine ⟨he, heHalf, he₁, he₂, he₃, heStar, heMG, heF, heExtra, ?_, ?_, ?_⟩
  · intro lam hlam ρ _
    change (if lam < 0 then d (-lam) ρ else BpTheta2.family φ₀ ρStar lam ρ) = _
    exact ite_eq_left hlam.2
  · funext ρ
    simp [dataFamily, CovRootB.family, BpTheta2.family]
  · intro lam hlam
    funext ρ
    exact ite_eq_right (not_lt.mpr hlam)

end CriticalCollapse.Cond
