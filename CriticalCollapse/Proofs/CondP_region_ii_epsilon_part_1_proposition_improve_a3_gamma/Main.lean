module

public import CriticalCollapse.Proofs.Skel.O2_A3
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
public import CriticalCollapse.Proofs.Skel.RR_64_C2w
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma
import CriticalCollapse.Proofs.CompRem183.Root
import CriticalCollapse.Proofs.Eps290.Approximate
import CriticalCollapse.Proofs.RiEps.EpsilonOrder
import CriticalCollapse.Proofs.RiiOwnerA.A3Gamma

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem Geom NCData Rrx294

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- Apply the reciprocal-lapse estimate to the full physical first strip.
The matching curve is contained up to its terminal outgoing edge, including when
the outgoing data seam meets the strip at just the incoming corner. -/
theorem P_region_ii_epsilon_part_1_proposition_improve_a3_gamma_of_skel
    (h_O2_A3 : Skel.O2_A3)
    (h_P_region_i_epsilon_proposition : Skel.P_region_i_epsilon_proposition)
    (h_P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps :
      Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps)
    (h_RR_64_C2w : Skel.RR_64_C2w) :
    Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma := by
  clear h_P_region_i_epsilon_proposition
    h_P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps h_RR_64_C2w
  intro n hn Λ hΛ B hB c α K hK
  obtain ⟨ηB, hηB, hcap, hEstimate⟩ := h_O2_A3 n hn Λ hΛ B hB K hK
  refine ⟨ηB, hηB, hcap, ?_⟩
  intro η hη θ
  obtain ⟨C, hC, estimate⟩ := hEstimate η hη
  refine ⟨C, hC, ?_⟩
  intro M1 M2 M3 M4 h1 h2 h3 h4
  obtain ⟨U, hU, E, hE, hStripEstimate⟩ := estimate M1 M2 M3 M4 h1 h2 h3 h4
  obtain ⟨UOrder, hUOrder, hOrder⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  refine ⟨min U UOrder, lt_min hU hUOrder.1, min E (1 / 16),
    lt_min hE (by norm_num), ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBackground hCenter ε hε cε S DB Ω r φ
    D Ωε rε φε hSD hSolution γ γε dv dve ℓ X Y vc uc J Jε g gε q qε Q Qε F Fε
    hpoint hdata Bbg δℓ hj2 Φ hboot hJQ k kε hRepresentation p hp
  have hIncoming {U' : ℝ} (hU' : min U UOrder ≤ U') : uIn ∈ Ico (-U') 0 :=
    ⟨(neg_le_neg hU').trans huIn.1, huIn.2⟩
  have hEpsilon {E' : ℝ} (hE' : min E (1 / 16) ≤ E') :
      ε ∈ Ioo 0 (min E' (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ hE')⟩
  have hεOrder := hEpsilon (min_le_right E (1 / 16))
  have hεSmall : ε < 1 / 16 := hεOrder.2.trans_le (min_le_left _ _)
  have hcε : cEps c ε ≠ 0 :=
    mul_ne_zero (by linarith only [hεSmall]) (b0Par_c_pos n hn).ne'
  have hEnd := uEps_neg hε.1
  have hSeamNeg : epsilonSeam c Λ ε < 0 := vCurveEps_neg _ _ _ _ hΛ hcε hEnd
  have hPast : IsBPast S S := ⟨Subset.rfl, fun _ _ _ hq _ => hq⟩
  have hCurve : vCurveEps c Λ ε = vc := Eps290.vCurveEps_eq_vCurve c Λ ε
  have hBoundary (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) : (u, vc u) ∈ S := by
    change ((uIn ≤ u ∧ u ≤ uEps ε ∧ vCurveEps c Λ ε u ≤ vc u ∧ vc u ≤ 0) ∧
      vc u ≤ epsilonSeam c Λ ε)
    rw [← hCurve]
    have hAbs : |uEps ε| ≤ |u| := by
      rw [abs_of_neg hEnd, abs_of_neg (hu.2.trans_lt hEnd), neg_le_neg_iff]
      exact hu.2
    have hPower : 0 ≤ 1 + alphaEps c ε / (cEps c ε) ^ 2 := by
      unfold alphaEps
      positivity
    have hCoeff : 0 ≤ (4 : ℝ) ^ zEps c ε * |Λ| ^ (1 / (cEps c ε) ^ 2) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hEdge : vCurveEps c Λ ε u ≤ epsilonSeam c Λ ε := by
      unfold epsilonSeam vCurveEps
      simp only [neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hAbs hPower) hCoeff
    exact ⟨⟨hu.1, hu.2, le_rfl, hEdge.trans hSeamNeg.le⟩, hEdge⟩
  exact (hStripEstimate uIn (hIncoming (min_le_left _ _)) V₀ hV₀
    Ωb rb φb hBackground hCenter ε (hEpsilon (min_le_left _ _)) D Ωε rε φε
    hSD hSolution S hPast hBoundary hpoint hdata hj2 hboot hJQ hRepresentation p hp).1

end CriticalCollapse.Cond
