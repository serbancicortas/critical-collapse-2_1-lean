module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.WeightedNull

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem

/-- The existence skeleton supplies the same prescribed solution to every estimate family. -/
theorem frozenRegionI_commonWitness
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
        ∃ S : GammaCe.NonCollapsingSolutionData (Elem.uEps ε)
            (NCData.vCurveEps c Λ ε (Elem.uEps ε)) ε Λ,
          S.domain = Ri211.regionK (c^2) (NCData.curveCoeffEps c Λ 0) uIn ∧
          S.domainEps = RIε ∧
          HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
          HasCenterData RIε (phiCenterLog cε) S.OmegaEpsSq S.radiusEps S.phiEps ∧
          (∀ v, (uEps, v) ∈ RIε →
            S.OmegaSq (uEps, v) = paperLapse n Ωb (uEps, v) ∧
            S.radius (uEps, v) = rb (toUV n (uEps, v)) ∧
            S.phi (uEps, v) = φb (toUV n (uEps, v))) ∧
          (∀ v, (uEps, v) ∈ RIε →
            let p := (uEps, v)
            Real.log (lapseGamma RIε S.OmegaEpsSq S.radiusEps p) -
              Real.log (garfinkleGamma cε p) =
              (1 - ε)^2 * (Real.log (lapseGamma S.domain S.OmegaSq S.radius p) -
                Real.log (garfinkleGamma c p))) ∧
          (∀ p ∈ RIε, partialV RIε S.radiusEps p ∈ Icc (1/4 : ℝ) (3/4)) ∧
          FrozenRegionIWeightedNull c Λ uIn ε C S.OmegaEpsSq S.radiusEps S.phiEps := by
  obtain ⟨U, hU, e, he, _, C, hC, H⟩ := hExist n hn Λ hΛ
  refine ⟨U, hU, e, he, C, hC, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hs hcenter ε hε
  have huInU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U (1/2 : ℝ))).trans huIn.1, huIn.2⟩
  obtain ⟨S, hB, hD, hCs, hCe, hTrace, hSlope, hCone, hWeighted⟩ :=
    H uIn huInU V₀ hV₀ Ωb rb φb hs hcenter ε hε
  have hDom := frozenRegionIEps_eq (b0c n) Λ uIn ε
  refine ⟨S, hB, hD.trans hDom.symm, hCs, hDom.symm ▸ hCe, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact hTrace v (hDom ▸ hv)
  · intro v hv
    simpa only [hDom, lapseGamma, Model2.renormLapse, frozenCutoff_eq, NCData.cEps] using hCone v (hDom ▸ hv)
  · intro p hp
    rw [hDom]
    exact (hSlope p (hDom ▸ hp)).1
  intro p hp
  have hpS := hDom ▸ hp
  simp only [hDom, frozenCutoff_eq] at hp ⊢
  have hEnergy := frozenIncomingEnergy_eq_clipped
    (D := NCData.regionIEps uIn (uEps ε) (b0c n) Λ ε)
    (f := fun q => S.phiEps q - garfinklePhi ((1 - ε) * b0c n) q)
    hpS.2.2.1 hpS.2.1 (fun q hq => hq.2.1)
  dsimp only [lapseGamma, e1Exponent]
  rw [hEnergy]
  obtain ⟨_, _, _, _, _, _, _, _, _,
    hGamma, hGammaLo, hGammaHi, hRadius, hRadiusLo, hRadiusHi,
    hRadiusV, hRadiusVCrude, hRadiusU, hRadiusRefined, hEnergyBound,
    hLogGamma, hLapseLo, hLapseHi, hGammaWeightLo, hGammaWeightHi,
    hPhi, hPhiU, hPhiV, hLogLapseV, hLogLapseU, hLapseV, hRadiusUVV,
    hRadiusUUV, hRadiusVV, hRadiusUU, hPhiRefined, hPhiURefined, hPhiVRefined, hPhiUV,
    hLogLapseVRefined, hLapse, hPhiVV, hPhiUVV, hLogLapseUVV, hLogLapseVV, hLapseVV,
    hRadiusVVV, hSqrtRadiusPhi, _, hPhiVVV, hLogLapseVVV⟩ := hWeighted p hpS
  exact ⟨hGamma, hGammaLo, hGammaHi, hRadius, hRadiusLo, hRadiusHi,
    hRadiusV, hRadiusVCrude, hRadiusU, hRadiusRefined, hEnergyBound,
    hLogGamma, hLapseLo, hLapseHi, hGammaWeightLo, hGammaWeightHi,
    hPhi, hPhiU, hPhiV, hLogLapseV, hLogLapseU, hLapseV, hRadiusUVV,
    hRadiusUUV, hRadiusVV, hRadiusUU, hPhiRefined, hPhiURefined, hPhiVRefined, hPhiUV,
    hLogLapseVRefined, hLapse, hPhiVV, hPhiUVV, hLogLapseUVV, hLogLapseVV, hLapseVV,
    hRadiusVVV, hSqrtRadiusPhi, hPhiVVV, hLogLapseVVV⟩

end CriticalCollapse.Cond
