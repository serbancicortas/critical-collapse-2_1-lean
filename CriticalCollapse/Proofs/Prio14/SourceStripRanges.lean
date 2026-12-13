module

public import CriticalCollapse.Proofs.Prio14.SourcePairing
public import Mathlib.Topology.Order.IntermediateValue
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed

@[expose] public section
namespace CriticalCollapse.Prio14
open Set MiscBGB Rrx294 Elem GammaCe NCData RrChainA

/-- Graph node S2-K20 (BDFAM-CLOSE §2.6). The power coordinate and
the source integral coordinate each map the closed outgoing strip interval
onto their full chart interval, with both endpoints included. -/
theorem source_strip_ranges_of_jacobian {n : ℕ} (hn : 1 ≤ n)
    {vE uE c eps k K : ℝ} {gamma : ℝ → ℝ}
    (hv : vE < 0) (hk : 0 < k)
    (hJac : ∀ W ∈ Icc (coordV n vE) 0,
      HasDerivWithinAt (stripOutgoingCoordinate uE c eps gamma)
        ((2 * |uE| ^ (c ^ 2) / gamma W) ^ (eps * (2 - eps)))
        (Icc (coordV n vE) 0) W ∧
      k ≤ (2 * |uE| ^ (c ^ 2) / gamma W) ^ (eps * (2 - eps)) ∧
      (2 * |uE| ^ (c ^ 2) / gamma W) ^ (eps * (2 - eps)) ≤ K) :
    let chi := stripOutgoingCoordinate uE c eps gamma
    ∀ uIn uEnd : ℝ,
      (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (Icc uIn uEnd ×ˢ Icc vE 0) =
        strip2 uIn uEnd (coordV n vE) ∧
      (fun p : ℝ × ℝ => (p.1, chi (coordV n p.2))) '' (Icc uIn uEnd ×ˢ Icc vE 0) =
        strip2 uIn uEnd (chi (coordV n vE)) := by
  intro chi uIn uEnd
  have hV := SmallB151.coordV_neg (n := n) hv
  have hPowerMaps : MapsTo (coordV n) (Icc vE 0) (Icc (coordV n vE) 0) := by
    intro v hvr
    have ha : |v| ≤ |vE| := by
      rw [abs_of_nonpos hvr.2, abs_of_neg hv]
      exact neg_le_neg hvr.1
    unfold coordV
    exact ⟨neg_le_neg (Real.rpow_le_rpow (abs_nonneg _) ha (by positivity)),
      neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)⟩
  have hPowerOnto : SurjOn (coordV n) (Icc vE 0) (Icc (coordV n vE) 0) := by
    intro W hW
    let v := -|W| ^ (2 * n)
    have hv0 : v ≤ 0 := neg_nonpos.mpr (by positivity)
    have heq : coordV n v = W := SmallB151.coordV_negPow hn hW.2
    refine ⟨v, ⟨?_, hv0⟩, heq⟩
    have hAbs := abs_le_abs_of_nonpos hW.2 hW.1
    calc
      vE = -|coordV n vE| ^ (2 * n) := (SmallB151.negPow_coordV hn hv.le).symm
      _ ≤ v := neg_le_neg (pow_le_pow_left₀ (abs_nonneg W) hAbs _)
  have hZero : chi 0 = 0 := stripOutgoingCoordinate_zero _ _ _ _
  have hCont : ContinuousOn chi (Icc (coordV n vE) 0) :=
    fun W hW => (hJac W hW).1.continuousWithinAt
  have hChiOnto : SurjOn chi (Icc (coordV n vE) 0) (Icc (chi (coordV n vE)) 0) := by
    intro W hW
    have hW' : W ∈ Icc (chi (coordV n vE)) (chi 0) := by simpa only [hZero] using hW
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hV.le hCont hW'
    exact ⟨x, hx, he⟩
  have hPair := source_pairing_of_jacobian hv hk hJac
  constructor
  · rw [strip2_eq_prod]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq.1, hPowerMaps hq.2⟩
    · intro hp
      obtain ⟨v, hv, hq⟩ := hPowerOnto hp.2
      exact ⟨(p.1, v), ⟨hp.1, hv⟩, Prod.ext rfl hq⟩
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hPair.2.2 uIn uEnd q.1 q.2 hq.1 hq.2
    · intro hp
      rw [strip2_eq_prod] at hp
      obtain ⟨W, hW, heW⟩ := hChiOnto hp.2
      obtain ⟨v, hv, heV⟩ := hPowerOnto hW
      exact ⟨(p.1, v), ⟨hp.1, hv⟩, Prod.ext rfl (congrArg chi heV |>.trans heW)⟩

/-- Graph node S2-K20 (BDFAM-CLOSE §2.6). On the actual source trace,
the landed coordinate comparison discharges the Jacobian bounds in the
closed-strip range identities. The data and chart equalities are those
of the source comparison theorem. -/
theorem source_strip_ranges_of_landed_comparability
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c eps uIn V0 : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      0 < eps → eps < 1 → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps,V) = D.radius (Eiib299.chartW n (uEps eps,V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps,V) = (2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1)) *
          D.OmegaSq (Eiib299.chartW n (uEps eps,V))) →
      let vE := epsilonSeam c Λ eps
      let gammaTrace := fun V => E.OmegaSq (uEps eps,V) /
        partialV E.domain E.radius (uEps eps,V)
      let chi := stripOutgoingCoordinate (uEps eps) c eps gammaTrace
      let source := Icc uIn (uEps eps) ×ˢ Icc vE 0
      (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' source =
        strip2 uIn (uEps eps) (coordV n vE) ∧
      (fun p : ℝ × ℝ => (p.1, chi (coordV n p.2))) '' source =
        strip2 uIn (uEps eps) (chi (coordV n vE)) := by
  obtain ⟨U, hU, A, hA, H⟩ := RrChainC.tildeVComparability n hn Λ hΛ
  refine ⟨U, hU, ?_⟩
  intro c eps uIn V0 hc he he1 hu huE hV0 D E S hs hd hr hO vE gammaTrace chi source
  have hBounds := H c eps uIn V0 hc he he1 hu huE hV0 D E hs hd hr hO
  have hEnd := (rrP_actualVSeamUnit D E he).1
  have hc0 : c ≠ 0 := by
    intro hz
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    subst c
    norm_num at hc
    have hpos : 0 < (2 * (n : ℝ) - 1) / (2 * n) := div_pos (by linarith) (by linarith)
    linarith
  have hne : cEps c eps ≠ 0 := mul_ne_zero (by linarith) hc0
  have hv : vE < 0 := vCurveEps_neg c Λ eps _ hΛ hne (uEps_neg he)
  have hF := (RrChainC.renormalizedCoordinate_jacobianContinuous (a := c ^ 2) E).mono
    (Icc_subset_Icc le_rfl hV0)
  have hk : 0 < A⁻¹ * (4 : ℝ) ^ (-(c ^ 2 + 2)) := by positivity
  apply source_strip_ranges_of_jacobian (by omega : 1 ≤ n) hv hk
  intro W hW
  have hW' : W ∈ Icc (epsilonVSeam n c Λ eps) 0 := hW
  have hDer := tildeV_hasDerivWithinAt hW' hF
  have hBoundsW := hBounds W hW'
  rw [tildeV_derivWithin hEnd hW' hF] at hBoundsW
  exact ⟨hDer, hBoundsW.1, hBoundsW.2.1⟩

end CriticalCollapse.Prio14
