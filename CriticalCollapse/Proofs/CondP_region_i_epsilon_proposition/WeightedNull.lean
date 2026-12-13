module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem

/-- The weighted double-null estimates displayed in the frozen proposition. -/
def FrozenRegionIWeightedNull (c Λ uIn ε C : ℝ) (Ω2ε rε φε : ℝ × ℝ → ℝ) : Prop :=
  let uEps := uEpsVal ε
  let cε := (1 - ε) * c
  let αε := alphaC cε
  let α := alphaC c
  let RIε := regionIEpsSet c Λ uIn ε
  ∀ p ∈ RIε,
    let φtε : ℝ × ℝ → ℝ := fun q => φε q - garfinklePhi cε q
    let γε : ℝ × ℝ → ℝ := lapseGamma RIε Ω2ε rε
    let γGε := garfinkleGamma cε
    let lΩε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2ε q)
    let lΩGε : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 cε q)
    |γε p - γGε p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |γGε p|) ∧
    C⁻¹ * |γGε p| ≤ |γε p| ∧ |γε p| ≤ C * |γGε p| ∧
    |rε p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |p.2 - p.1|) ∧
    C⁻¹ * (|p.1| - |p.2|) ≤ rε p ∧ rε p ≤ C * (|p.1| - |p.2|) ∧
    |partialV RIε rε p - partialV RIε garfinkleR p| ≤
      C * (rε p ^ 2 * |p.1 / p.2| ^ (cε ^ 2)) ∧
    |partialV RIε rε p - partialV RIε garfinkleR p| ≤ C * |p.1| ^ (2 - αε) ∧
    |partialU RIε rε p - partialU RIε garfinkleR p| ≤
      C * min (rε p ^ 2 * |p.1 / p.2| ^ (cε ^ 2)) (rε p * |p.1|) ∧
    |rε p - garfinkleR p| ≤
      C * min (rε p ^ 3 * |p.1 / p.2| ^ (cε ^ 2)) (rε p ^ 2 * |p.1|) ∧
    (∫ v' in p.1..p.2, partialV RIε φtε (p.1, v') ^ 2) +
        (∫ u' in p.1..p.2, partialU RIε φtε (u', p.2) ^ 2) ≤
      C * (rε p * |p.1| ^ (2 - αε + αε * ((1 - cε ^ 2) / cε ^ 2))) ∧
    |Real.log (γε p) - Real.log (γGε p)| ≤ C * |p.1| ^ (2 - αε) ∧
    C⁻¹ * |p.1 / p.2| ^ (cε ^ 2) ≤ Ω2ε p ∧ Ω2ε p ≤ C * |p.1 / p.2| ^ (cε ^ 2) ∧
    C⁻¹ * |p.1 / p.2| ^ (cε ^ 2) ≤ γε p ∧ γε p ≤ C * |p.1 / p.2| ^ (cε ^ 2) ∧
    |φtε p| ≤ C * (rε p * |p.1| ^ (e1Exponent cε)) ∧
    |partialU RIε φtε p| ≤ C * |p.1| ^ (e1Exponent cε) ∧
    |partialV RIε φtε p| ≤
      C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2) + |p.1| ^ (e1Exponent cε)) ∧
    |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
      C * (|p.1| ^ ((3 / 2 : ℝ) + αε / (2 * cε ^ 2) - αε) /
          |p.2| ^ (1 / 2 : ℝ)) +
        (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)
          else 0) ∧
    |partialU RIε lΩε p - partialU RIε lΩGε p| ≤ C * |p.1| ^ (e1Exponent cε) ∧
    |partialV RIε Ω2ε p| ≤ C * (|p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
    |partialU RIε (partialV RIε (partialV RIε rε)) p| ≤
      C * |p.1 / p.2| ^ (cε ^ 2 + 1) ∧
    |partialU RIε (partialU RIε (partialV RIε rε)) p| ≤
      C * |p.1 / p.2| ^ (cε ^ 2) ∧
    |partialV RIε (partialV RIε rε) p| ≤ C * (rε p * |p.1 / p.2| ^ (cε ^ 2 + 1)) ∧
    |partialU RIε (partialU RIε rε) p| ≤ C * |p.1| ∧
    |φtε p| ≤
      C * min (rε p ^ 3 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
          |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ)))
        (rε p ^ 2 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
          |p.2| ^ (-cε ^ 2 + (1 / 2 : ℝ))) ∧
    |partialU RIε φtε p| ≤
      C * min (rε p ^ 2 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
          |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ)))
        (rε p * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
          |p.2| ^ (-cε ^ 2 + (1 / 2 : ℝ))) ∧
    |partialV RIε φtε p| ≤
      C * (rε p ^ 2 * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
        |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ))) ∧
    |partialU RIε (partialV RIε φtε) p| ≤
      C * (rε p * |p.1| ^ (cε ^ 2 - (1 / 2 : ℝ)) *
        |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ))) ∧
    |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
      C * (rε p * |p.1| ^ (cε ^ 2 + (1 / 2 : ℝ)) *
          |p.2| ^ (-cε ^ 2 - (1 / 2 : ℝ))) +
        (if uEps < p.2 then C * ε * rε p * |uEps / p.2| ^ (c ^ 2 + 1) else 0) ∧
    |Ω2ε p - garfinkleOmega2 cε p| ≤
      C * (rε p * |p.1| ^ (2 * cε ^ 2 + (1 / 2 : ℝ)) *
          |p.2| ^ (-2 * cε ^ 2 + (1 / 2 : ℝ))) +
        (if uEps < p.2 then C * ε * |uEps| ^ (2 - α) * |p.1 / p.2| ^ (cε ^ 2)
          else 0) ∧
    |partialV RIε (partialV RIε φtε) p| ≤
      C * (rε p * |p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
    |partialU RIε (partialV RIε (partialV RIε φtε)) p| ≤
      C * (|p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
    |partialU RIε (partialV RIε (partialV RIε lΩε)) p -
        partialU RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
      C * (|p.1| ^ (cε ^ 2) * |p.2| ^ (-cε ^ 2 - 1)) ∧
    |partialV RIε (partialV RIε lΩε) p - partialV RIε (partialV RIε lΩGε) p +
        Λ / 2| ≤
      C * |p.1 / p.2| ^ (cε ^ 2 + 1) +
        (if uEps < p.2 then
          C * ε * (|uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) +
            rε p ^ 2 * |uEps / p.2| ^ (2 * c ^ 2 + 2)) else 0) ∧
    |partialV RIε (partialV RIε Ω2ε) p -
        partialV RIε (partialV RIε (garfinkleOmega2 cε)) p| ≤
      C * |p.1 / p.2| ^ (2 * cε ^ 2 + (3 / 2 : ℝ)) +
        (if uEps < p.2 then
          C * |p.1 / p.2| ^ (cε ^ 2 : ℝ) *
            (ε * (|uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 2 : ℝ) +
                rε p ^ (2 : ℕ) * |uEps / p.2| ^ (2 * c ^ 2 + 2 : ℝ)) +
              |p.2| ^ (-1 : ℝ) *
                (ε * |uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 1 : ℝ)) +
              |p.2| ^ (-2 : ℝ) * (ε * |uEps| ^ (2 - α : ℝ)))
        else (0 : ℝ)) ∧
    |partialV RIε (partialV RIε (partialV RIε rε)) p| ≤
      C * (|p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (-cε ^ 2 - 2)) ∧
    (p.1 < p.2 →
      |partialU RIε (partialV RIε (partialV RIε (partialV RIε
          (fun q => Real.sqrt (rε q) * φtε q)))) p| ≤
        C * (rε p ^ (-(1 / 2) : ℝ) * |p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2))) ∧
    |partialV RIε (partialV RIε (partialV RIε φtε)) p| ≤
      C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) ∧
    |partialV RIε (partialV RIε (partialV RIε lΩε)) p -
        partialV RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
      C * (|p.1| ^ (cε ^ 2 + 1) * |p.2| ^ (-cε ^ 2 - 2)) +
        (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3)
          else 0)

/-- The existence skeleton supplies the frozen weighted double-null block
on its source realization. The trace here is the paper-chart pullback of
the skeleton's barred background. -/
theorem regionIEpsilon_weightedNull_of_skel
    (hExist : Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-min U (1/2)) (0 : ℝ), ∀ V₀ > 0,
      ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
        let c := b0c n
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let RIε := regionIEpsSet c Λ uIn ε
        ∃ Ω2ε rε φε : ℝ × ℝ → ℝ,
          uIn < uEps ∧
          IsDoubleNullSolution 3 Λ RIε Ω2ε rε φε ∧
          HasCenterData RIε (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ RIε →
            rε (uEps, v) = rb (toUV n (uEps, v)) ∧
            φε (uEps, v) = (1 - ε) * φb (toUV n (uEps, v))) ∧
          (∀ p ∈ RIε, 0 < partialV RIε rε p) ∧
          FrozenRegionIWeightedNull c Λ uIn ε C Ω2ε rε φε := by
  obtain ⟨U, hU, e, he, _, C, hC, H⟩ := hExist n hn Λ hΛ
  refine ⟨U, hU, e, he, C, hC, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hs hcenter ε hε
  dsimp only [FrozenRegionIWeightedNull]
  rw [frozenRegionIEps_eq, frozenCutoff_eq]
  have huInU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U (1/2 : ℝ))).trans huIn.1, huIn.2⟩
  have huIn1 : -1 < uIn := by
    have h := huIn.1
    have hhalf := min_le_right U (1/2 : ℝ)
    linarith
  have huE := ((bn01_between_iff huIn.2 huIn1 hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))).1
  obtain ⟨S, _, hD, _, hCenter, hTrace, hSlope, _, hWeighted⟩ :=
    H uIn huInU V₀ hV₀ Ωb rb φb hs hcenter ε hε
  refine ⟨S.OmegaEpsSq, S.radiusEps, S.phiEps, huE, ?_, hCenter, ?_, ?_, ?_⟩
  · simpa only [hD] using S.solutionEps
  · intro v hv
    have hvCone : v ∈ Icc (uEps ε) (NCData.vCurveEps (b0c n) Λ ε (uEps ε)) :=
      ⟨hv.2.2.1, hv.2.2.2⟩
    obtain ⟨_, hr, hφ⟩ := hTrace v hv
    exact ⟨(S.radius_data v hvCone).trans hr,
      (S.scalar_data v hvCone).trans (congrArg ((1 - ε) * ·) hφ)⟩
  · intro p hp
    exact (by norm_num : (0 : ℝ) < 1/4).trans_le (hSlope p hp).1.1
  · intro p hp
    have hEnergy := frozenIncomingEnergy_eq_clipped
      (D := NCData.regionIEps uIn (uEps ε) (b0c n) Λ ε)
      (f := fun q => S.phiEps q - garfinklePhi ((1 - ε) * b0c n) q)
      hp.2.2.1 hp.2.1 (fun q hq => hq.2.1)
    dsimp only [lapseGamma, e1Exponent]
    rw [hEnergy]
    obtain ⟨_, _, _, _, _, _, _, _, _,
      hGamma, hGammaLo, hGammaHi, hRadius, hRadiusLo, hRadiusHi,
      hRadiusV, hRadiusVCrude, hRadiusU, hRadiusRefined, hEnergyBound,
      hLogGamma, hLapseLo, hLapseHi, hGammaWeightLo, hGammaWeightHi,
      hPhi, hPhiU, hPhiV, hLogLapseV, hLogLapseU, hLapseV, hRadiusUVV,
      hRadiusUUV, hRadiusVV, hRadiusUU, hPhiRefined, hPhiURefined, hPhiVRefined, hPhiUV,
      hLogLapseVRefined, hLapse, hPhiVV, hPhiUVV, hLogLapseUVV, hLogLapseVV, hLapseVV,
      hRadiusVVV, hSqrtRadiusPhi, _, hPhiVVV, hLogLapseVVV⟩ := hWeighted p hp
    exact ⟨hGamma, hGammaLo, hGammaHi, hRadius, hRadiusLo, hRadiusHi,
      hRadiusV, hRadiusVCrude, hRadiusU, hRadiusRefined, hEnergyBound,
      hLogGamma, hLapseLo, hLapseHi, hGammaWeightLo, hGammaWeightHi,
      hPhi, hPhiU, hPhiV, hLogLapseV, hLogLapseU, hLapseV, hRadiusUVV,
      hRadiusUUV, hRadiusVV, hRadiusUU, hPhiRefined, hPhiURefined, hPhiVRefined, hPhiUV,
      hLogLapseVRefined, hLapse, hPhiVV, hPhiUVV, hLogLapseUVV, hLogLapseVV, hLapseVV,
      hRadiusVVV, hSqrtRadiusPhi, hPhiVVV, hLogLapseVVV⟩

end CriticalCollapse.Cond
