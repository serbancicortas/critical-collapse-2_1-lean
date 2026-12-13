module

public import CriticalCollapse.Proofs.RIBridge.IdentifiedWeighted
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set Elem B0 B0x287 NCData GammaCe DoubleNull

/-- Graph node P:region-i-epsilon-proposition (L2509–2513).
Every triple supplied with the frozen solution, centre and trace clauses can be used
literally as the three perturbed fields. The background representatives are literal too. -/
theorem regionI_packageFrozen (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 > 0, ∀ Cbg > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let c := b0c n
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsSection3to5Background n c Λ uIn V0 Cbg Ω r φ Ωb rb φb →
      ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
        let t := uEps ε
        let F := regionIEpsSet c Λ uIn ε
        ∀ Ωε rε φε : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ F Ωε rε φε →
          HasCenterData F (phiCenterLog ((1-ε)*c)) Ωε rε φε →
          (∀ v, (t,v) ∈ F → rε (t,v) = r (t,v) ∧ φε (t,v) = (1-ε)*φ (t,v)) →
          ∃ S : NonCollapsingSolutionData t (vCurveEps c Λ ε t) ε Λ,
            S.domain = Ri211.regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
            S.domainEps = regionIEps uIn t c Λ ε ∧
            S.OmegaSq = Ω ∧ S.radius = r ∧ S.phi = φ ∧
            S.OmegaEpsSq = Ωε ∧ S.radiusEps = rε ∧ S.phiEps = φε ∧
            HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi ∧
            HasCenterData S.domainEps (phiCenterLog ((1-ε)*c)) S.OmegaEpsSq S.radiusEps S.phiEps := by
  obtain ⟨U, hU, e, he, hcap, _, _, H⟩ := regionI_identifiedWeighted n hn Λ hΛ
  refine ⟨U, hU, e, he, hcap, ?_⟩
  intro uIn hu V0 hV Cbg hC Ωb rb φb c Ω r φ hBg ε hε t F Ωε rε φε hSol hCentre hData
  obtain ⟨S, hB, hD, hΩ, hr, hφ, hCB, _⟩ := H uIn hu V0 hV Cbg hC Ωb rb φb hBg ε hε
  have hSF : S.domainEps = F := hD.trans (Cond.frozenRegionIEps_eq c Λ uIn ε).symm
  have coneF v (hv : v ∈ Icc t (vCurveEps c Λ ε t)) := hSF ▸ S.coneEps v hv
  have hVertex := hCentre.2 _ (coneF t ⟨le_rfl, S.hab.le⟩) rfl
  have hrV : EqOn (partialV S.domain S.radius) (partialV S.domain r) S.domain :=
    fun _ hp => partialV_congr hr hp
  have ht := S.cone t ⟨le_rfl, S.hab.le⟩
  let T : NonCollapsingSolutionData t (vCurveEps c Λ ε t) ε Λ := {
    domain := S.domain
    domainEps := F
    OmegaSq := Ω
    radius := r
    phi := φ
    OmegaEpsSq := Ωε
    radiusEps := rε
    phiEps := φε
    hab := S.hab
    solution := GarfProv.solution_congr hΩ.symm hr.symm hφ.symm S.solution
    solutionEps := hSol
    cone := S.cone
    coneEps := coneF
    radius_data := fun v hv => (hData v (coneF v hv)).1
    scalar_data := fun v hv => (hData v (coneF v hv)).2
    dRadius_pos := fun v hv => (S.dRadius_pos v hv).trans_eq (hrV (S.cone v hv))
    Omega_vertex := (hΩ ht).symm.trans S.Omega_vertex
    OmegaEps_vertex := hVertex.2.2.2.2.1
    dRadius_vertex := (hrV ht).symm.trans S.dRadius_vertex }
  exact ⟨T, hB, Cond.frozenRegionIEps_eq c Λ uIn ε, rfl, rfl, rfl, rfl, rfl, rfl,
    RiiOwnerA.riiBc_centerData_congr hΩ.symm hr.symm hφ.symm hCB, hCentre⟩

end CriticalCollapse.RIBridge
