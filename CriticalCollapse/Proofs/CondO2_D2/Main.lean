module

public import CriticalCollapse.Proofs.Skel.BTHETA
public import CriticalCollapse.Proofs.Skel.IIF_PHI
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_D2
public import CriticalCollapse.Proofs.Skel.O2_ID
public import CriticalCollapse.Proofs.CondO2_D2.Characteristic
public import CriticalCollapse.Proofs.CondO2_D2.CornerFailure

/-!
The characteristic estimates use the original solution domains for the two
Bondi expressions. The corrected transport identity takes the derivative
along a closed incoming characteristic. InitialEdge, CornerFailure, address the earlier ambient-domain formulation.
-/

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem Geom MiscBGB

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- The corrected O2-D2 estimate on a backward-past bootstrap set. Its
pointwise premises supply the radius and scalar difference bounds. The
class-3 field equations give the transport along the closed characteristic. -/
theorem O2_D2_of_skel (h_BTHETA : Skel.BTHETA) (h_IIF_PHI : Skel.IIF_PHI)
    (h_IIF_R : Skel.IIF_R) (h_O2_ID : Skel.O2_ID) : Skel.O2_D2 := by
  unfold Skel.O2_D2
  intro n hn c α
  obtain ⟨η₀, hη₀, hη₀α, estimates⟩ := O2D2.firstStripD2Estimates h_BTHETA n hn
  refine ⟨η₀, hη₀, hη₀α, ?_⟩
  intro Λ hΛ η hη θ B hB
  have hc : c^2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  obtain ⟨UG, hUG, _, _, geometry⟩ := O2D2.characteristicGeometry n hn c Λ hΛ hc
  obtain ⟨C, hC, U, hU, E, hE, hEmax, estimate⟩ := estimates Λ hΛ η hη B hB
  refine ⟨C, hC, min U UG, lt_min hU hUG, min E (1 / 2),
    lt_min hE (by norm_num), (min_le_left _ _).trans hEmax, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBg hCenter ε hε cε S T DB Ω r φ D Ωε rε φε hSub hSol
    S' hPast _hMatching γ γε V dv dvε ℓ X Y inv R Φ scaled P Q δm uc Θ Θε Ψ kernel
    hRows hDifferences hWeights p hp
  have hu : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left U UG)).trans huIn.1, huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨(neg_le_neg (min_le_right U UG)).trans huIn.1, huIn.2⟩
  have he : ε ∈ Ioo 0 (min E (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have heG : ε ∈ Ioc 0 (1 / 2 : ℝ) :=
    ⟨hε.1, hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨_, _, hv, _, _, hCharacteristic, _⟩ := geometry uIn huG ε heG S' hPast p hp
  apply estimate uIn hu V₀ hV₀ Ωb rb φb hBg hCenter ε he D Ωε rε φε hSub hSol S' hPast p hp
  · intro t ht
    exact hRows (t, p.2) (hCharacteristic t ht)
  · intro t ht
    have hz := hCharacteristic t ht
    have hInv : inv (toUV n (t, p.2)) = (t, p.2) :=
      Prod.ext rfl ((background_power_chart 2 hn).leftInvOn hv)
    exact hDifferences (toUV n (t, p.2)) ⟨(t, p.2), hPast.1 hz, rfl⟩ (by rw [hInv]; exact hz)
  · exact hWeights p hp

end CriticalCollapse.Cond
