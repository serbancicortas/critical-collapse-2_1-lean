module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.PrescribedUniqueness

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem B0 B0x287 GammaCe Ri211 DoubleNull

set_option autoImplicit false

/-- The characteristic data identify the epsilon fields from the weighted
existence theorem with those of any admissible pair on the same Region I. -/
theorem prescribed_epsilon_eqOn {c Λ uIn ε : ℝ} (hΛ : Λ < 0) (hε : 0 < ε)
    (S T : NonCollapsingSolutionData (uEps ε) (vCurveEps c Λ ε (uEps ε)) ε Λ)
    (hS : S.domainEps = regionIEps uIn (uEps ε) c Λ ε)
    (hT : T.domainEps = regionIEps uIn (uEps ε) c Λ ε)
    (hcS : HasCenterData S.domainEps (phiCenterLog (cEps c ε))
      S.OmegaEpsSq S.radiusEps S.phiEps)
    (hcT : HasCenterData T.domainEps (phiCenterLog (cEps c ε))
      T.OmegaEpsSq T.radiusEps T.phiEps)
    (hr : ∀ v, (uEps ε, v) ∈ S.domainEps → S.radius (uEps ε, v) = T.radius (uEps ε, v))
    (hφ : ∀ v, (uEps ε, v) ∈ S.domainEps → S.phi (uEps ε, v) = T.phi (uEps ε, v)) :
    EqOn S.OmegaEpsSq T.OmegaEpsSq S.domainEps ∧
      EqOn S.radiusEps T.radiusEps S.domainEps ∧ EqOn S.phiEps T.phiEps S.domainEps := by
  have hcorner := hS ▸ S.coneEps (uEps ε) ⟨le_rfl, S.hab.le⟩
  have h :=
    regionI_eq_of_prescribed_edges hΛ (uEps_neg hε) hcorner.1 S.hab
      (hS ▸ S.solutionEps) (hT ▸ T.solutionEps) (hS ▸ hcS) (hT ▸ hcT)
      (fun v hv => (S.radius_data v hv).trans
        ((hr v (S.coneEps v hv)).trans (T.radius_data v hv).symm))
      (fun v hv => (S.scalar_data v hv).trans
        ((congrArg ((1 - ε) * ·) (hφ v (S.coneEps v hv))).trans (T.scalar_data v hv).symm))
      (fun v hv => by
        rw [← hT, T.dRadius_eq hv]
        exact T.dRadius_pos v hv)
  exact ⟨fun p hp => (h p (hS ▸ hp)).1, fun p hp => (h p (hS ▸ hp)).2.1,
    fun p hp => (h p (hS ▸ hp)).2.2⟩

/-- The weighted existence predecessor supplies the outgoing and incoming
radius margins and the radial weight inputs for every admissible pair,
by uniqueness of the common characteristic development. -/
theorem epsilon_radial_source_rows_of_skel
    (hExist : Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let a := uEps ε
      let D := regionIEps uIn a c Λ ε
      ∀ S : NonCollapsingSolutionData a (vCurveEps c Λ ε a) ε Λ,
      S.domainEps = D →
      HasCenterData D (phiCenterLog (cEps c ε)) S.OmegaEpsSq S.radiusEps S.phiEps →
      (∀ v, (a, v) ∈ D →
        S.radius (a, v) = rb (toUV n (a, v)) ∧ S.phi (a, v) = φb (toUV n (a, v))) →
      let d := (cEps c ε)^2
      let φerr := fun p => S.phiEps p - garfinklePhi (cEps c ε) p
      ∀ p ∈ D, partialV D S.radiusEps p ∈ Icc (1/4 : ℝ) (3/4) ∧
        -partialU D S.radiusEps p ∈ Icc (1/4 : ℝ) (3/4) ∧
        S.radiusEps p ≤ C * (|p.1| - |p.2|) ∧
        |Model2.renormLapse D S.OmegaEpsSq S.radiusEps p| ≤ C * |p.1 / p.2|^d ∧
        |partialV D (partialV D S.radiusEps) p| ≤ C * (S.radiusEps p * |p.1 / p.2|^(d+1)) ∧
        |partialV D (partialV D (partialV D S.radiusEps)) p| ≤ C * (|p.1|^(d+2) * |p.2|^(-d-2)) ∧
        |partialV D φerr p| ≤ C * (S.radiusEps p^2 * |p.1|^(d-1/2) * |p.2|^(-d-1/2)) ∧
        |partialV D (partialV D φerr) p| ≤ C * (S.radiusEps p * |p.1|^d * |p.2|^(-d-1)) ∧
        |partialV D (partialV D (partialV D φerr)) p| ≤ C * (|p.1|^(d+1) * |p.2|^(-d-2)) ∧
        |partialU D φerr p| ≤ C * (S.radiusEps p * |p.1|^(d-1/2) * |p.2|^(-d+1/2)) ∧
        |partialU D (partialV D φerr) p| ≤ C * (S.radiusEps p * |p.1|^(d-1/2) * |p.2|^(-d-1/2)) ∧
        |partialU D (partialV D (partialV D φerr)) p| ≤ C * (|p.1|^d * |p.2|^(-d-1)) := by
  obtain ⟨U, hU, e, he, hecap, C, hC, H⟩ := hExist n hn Λ hΛ
  refine ⟨U, hU, e, he, hecap, C, hC, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hsol hcent ε hε c a D S hS hcS hMatch d φerr p hp
  obtain ⟨T, _, hT, _, hcT, hMatchingT, hMargins, _, hRows⟩ :=
    H uIn huIn V₀ hV₀ Ωb rb φb hsol hcent ε hε
  have onCone (v : ℝ) (hv : (a, v) ∈ S.domainEps) : (a, v) ∈ D := hS ▸ hv
  obtain ⟨hLapse, hRadius, hScalar⟩ := prescribed_epsilon_eqOn hΛ hε.1 S T hS hT
    (hS.symm ▸ hcS) (hT.symm ▸ hcT)
    (fun v hv => (hMatch v (onCone v hv)).1.trans (hMatchingT v (onCone v hv)).2.1.symm)
    (fun v hv => (hMatch v (onCone v hv)).2.trans (hMatchingT v (onCone v hv)).2.2.symm)
  have hR : EqOn S.radiusEps T.radiusEps D := hS ▸ hRadius
  have hO : EqOn S.OmegaEpsSq T.OmegaEpsSq D := hS ▸ hLapse
  have hφ : EqOn S.phiEps T.phiEps D := hS ▸ hScalar
  have hV : EqOn (partialV D S.radiusEps) (partialV D T.radiusEps) D :=
    fun q hq => partialV_congr hR hq
  have hVV : EqOn (partialV D (partialV D S.radiusEps)) (partialV D (partialV D T.radiusEps)) D :=
    fun q hq => partialV_congr hV hq
  have hError : EqOn φerr (fun q => T.phiEps q - garfinklePhi (cEps c ε) q) D :=
    fun q hq => congrArg (fun x => x - garfinklePhi (cEps c ε) q) (hφ hq)
  have hErrorV := fun q (hq : q ∈ D) => partialV_congr hError hq
  have hErrorVV := fun q (hq : q ∈ D) => partialV_congr hErrorV hq
  have hErrorVVV := partialV_congr hErrorVV hp
  have hGamma : Model2.renormLapse D S.OmegaEpsSq S.radiusEps p =
      Model2.renormLapse D T.OmegaEpsSq T.radiusEps p := by
    unfold Model2.renormLapse
    rw [hO hp, hV hp]
  rw [hV hp, partialU_congr hR hp, hR hp, hGamma, hVV hp, partialV_congr hVV hp,
    hErrorV p hp, hErrorVV p hp, hErrorVVV,
    partialU_congr hError hp, partialU_congr hErrorV hp, partialU_congr hErrorVV hp]
  obtain ⟨radiusV, radiusU⟩ := hMargins p hp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      _, _, radius, _, _, _, _, _, _, _, _, _,
      gamma, _, _, _, _, _, _, _, _, radiusVV, _, _,
      scalarU, scalarV, scalarUV, _, _, scalarVV, scalarUVV, _, _, _, radiusVVV, _,
      _, scalarVVV, _⟩ := hRows p hp
  have hG : 0 ≤ Model2.renormLapse D T.OmegaEpsSq T.radiusEps p := by
    unfold Model2.renormLapse
    exact div_nonneg
      ((hT ▸ T.solutionEps.2.2.2.2.2.1) p hp).le
      ((by norm_num : (0 : ℝ) ≤ 1/4).trans radiusV.1)
  exact ⟨radiusV, radiusU, radius, (abs_of_nonneg hG).trans_le gamma,
    radiusVV, radiusVVV, scalarV, scalarVV, scalarVVV,
    scalarU.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le), scalarUV, scalarUVV⟩

end CriticalCollapse.Cond
