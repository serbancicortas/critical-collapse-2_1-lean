module

public import CriticalCollapse.Proofs.Skel.BN_13
public import CriticalCollapse.Proofs.Skel.COV_CUTm
public import CriticalCollapse.Proofs.Skel.COV_EPS
public import CriticalCollapse.Proofs.Skel.COV_ROOT_exist_maximal
public import CriticalCollapse.Proofs.Bpx292.Existence

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0x287

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- COVERING §5, step 5. The target skeleton supplies the branch developments and the
radial inverse on the common interval. The three predecessor arguments preserve the
conditional interface. -/
theorem COV_ROOT_exist_maximal_of_skel
    (h_BN_13 : Skel.BN_13) (h_COV_CUTm : Skel.COV_CUTm) (h_COV_EPS : Skel.COV_EPS) :
    Skel.COV_ROOT_exist_maximal := by
  intro n hn Λ hΛ c η hη κ C CI Cd Cc εMG hCI hCd hCc hεMG
    uIn₀ huIn₀ V₀ hV₀ Ωbg rbg φbg hbg CE κ₁ V₆ VSharp VFlat r₀
    rIn hrIn u₁ hu₁ hCut ρStar hρStar ε₂ ε₃ hc UF εF εStar hεStar extra hExtra
    K r φ e T X ξ hInverse d φ₀ family vStar hZero hNeg hPos lam hLam
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · exact (hNeg lam ⟨hLam.1, hneg⟩).1
  · have hDatum : family 0 = φ₀ := by
      funext ρ
      simp [family, CovRootB.family, BpTheta2.family]
    rw [hDatum]
    exact ⟨_, _, _, _, hZero⟩
  · have hRadius : vStar / 2 = ρStar := by
      dsimp [vStar, gaugeF, ρStar]
      ring
    have hDatum : family lam = Bpx292.phiLam φ₀ vStar lam := by
      funext ρ
      simp only [family, CovRootB.family, ite_eq_right hpos.not_gt, BpTheta2.family,
        Bpx292.phiLam, hRadius]
    rw [hDatum]
    obtain ⟨D, Ω, R, ψ, hmax, _⟩ :=
      Bpx292.bpExistLam_maximal_of_development (hPos lam ⟨hpos, hLam.2⟩)
    exact ⟨D, Ω, R, ψ, hmax⟩

end CriticalCollapse.Cond
