module

public import CriticalCollapse.Proofs.AxcLip.ReducedMap

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.318-L.321):
all three actual reduced-map components satisfy the source Lipschitz matrix
in the punctured bounded-continuous norm. -/
theorem gtAxcLipschitz_component_estimates {e : Edges} {η ηe a b E₀ PiBound G Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U V : Input η) (hU : InBall PiBound G U) (hV : InBall PiBound G V)
    (hgeo : (E₀ + G) * η ≤ (1 / 50) * min a b) (hη1 : η ≤ 1)
    (hω : G * η ^ 2 ≤ 1) :
    let F := reducedPhi he hη hηe Λ U hU hgeo hη1 hω
    let H := reducedPhi he hη hηe Λ V hV hgeo hη1 hω
    ‖F.p - H.p‖ ≤ (2 / 3) * ‖U.p - V.p‖ +
      (transportConstant E₀ (slopeGamma a b) PiBound * η / slopeMin a b) * ‖U.gr - V.gr‖ ∧
    ‖F.gr - H.gr‖ ≤ (|Λ| * expBound E₀ * (1 + a + b) * η ^ 2) *
      (‖U.gω - V.gω‖ + ‖U.gr - V.gr‖) ∧
    ‖F.gω - H.gω‖ ≤ (qBound E₀ (slopeGamma a b) PiBound + 2 * slopeGamma a b * PiBound) * ‖U.p - V.p‖ +
      (PiBound * (E₀ + 6 * slopeGamma a b * PiBound) * η / slopeMin a b) * ‖U.gr - V.gr‖ +
      (|Λ| / 2 * expBound E₀ * η ^ 2) * ‖U.gω - V.gω‖ := by
  dsimp only
  let F := reducedPhi he hη hηe Λ U hU hgeo hη1 hω
  let H := reducedPhi he hη hηe Λ V hV hgeo hη1 hω
  have ht := gtAxcLipschitz_scalar_estimates he hη hηe U V hU hV hgeo
  have hE : 0 < E₀ := by linarith [he.bound_one]
  have he0 : 0 ≤ expBound E₀ := Real.exp_nonneg _
  have hγ : 0 ≤ slopeGamma a b := (by norm_num : (0 : ℝ) ≤ 1).trans (slopeGamma_one_le he.a_pos he.b_pos)
  have hPi : 0 ≤ PiBound := (norm_nonneg V.p).trans hV.2.2
  have hm : 0 < slopeMin a b := lt_min he.a_pos he.b_pos
  have ha : 0 < a := he.a_pos
  have hb : 0 < b := he.b_pos
  refine ⟨?_, ?_, ?_⟩
  · change ‖pReduced he hη hηe U hU hgeo - pReduced he hη hηe V hV hgeo‖ ≤ _
    convert ht.2 using 1; ring
  · apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro z
    change |F.gr z - H.gr z| ≤ _
    have h1 := congrArg Prod.fst (reducedPhi_apply he hη hηe Λ U hU hgeo hη1 hω z)
    have h2 := congrArg Prod.fst (reducedPhi_apply he hη hηe Λ V hV hgeo hη1 hω z)
    change F.gr z = (phi e Λ U ⟨z.1, z.2⟩).1 at h1
    change H.gr z = (phi e Λ V ⟨z.1, z.2⟩).1 at h2
    rw [h1, h2]
    exact phi_radius_sub_le he hη hηe hU hV hgeo hη1 hω ⟨z.1, z.2⟩
  · let qU := qReduced he hη hηe U hU hgeo
    let qV := qReduced he hη hηe V hV hgeo
    let eU := exponentField he hη hηe U hU hω
    let eV := exponentField he hη hηe V hV hω
    have hQ := qReduced_norm_le he hη hηe U hU hgeo
    have hD := exponentField_sub_norm_le he hη hηe U V hU hV hω
    have heq : F.gω - H.gω = (U.p - V.p) * qU + V.p * (qU - qV) + (|Λ| / 2) • (eU - eV) := by
      apply BoundedContinuousFunction.ext
      intro z
      change U.p z * qU z + |Λ| / 2 * eU z - (V.p z * qV z + |Λ| / 2 * eV z) = _
      simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_sub,
        BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
      ring
    change ‖F.gω - H.gω‖ ≤ _
    rw [heq]
    have h1 := norm_add_le ((U.p - V.p) * qU + V.p * (qU - qV)) ((|Λ| / 2) • (eU - eV))
    have h2 := norm_add_le ((U.p - V.p) * qU) (V.p * (qU - qV))
    have h3 := (norm_mul_le (U.p - V.p) qU).trans
      (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    have h4 := (norm_mul_le V.p (qU - qV)).trans
      (mul_le_mul hV.2.2 ht.1 (norm_nonneg _) hPi)
    have h5 : ‖(|Λ| / 2) • (eU - eV)‖ ≤ |Λ| / 2 *
        (expBound E₀ * η ^ 2 * ‖U.gω - V.gω‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |Λ| / 2)]
      exact mul_le_mul_of_nonneg_left hD (by positivity)
    calc
      _ ≤ ‖U.p - V.p‖ * qBound E₀ (slopeGamma a b) PiBound +
          PiBound * (2 * slopeGamma a b * ‖U.p - V.p‖ +
            (E₀ + 6 * slopeGamma a b * PiBound) * η * ‖U.gr - V.gr‖ / slopeMin a b) +
          |Λ| / 2 * (expBound E₀ * η ^ 2 * ‖U.gω - V.gω‖) := by nlinarith
      _ = _ := by ring

end CriticalCollapse.AxcLip
