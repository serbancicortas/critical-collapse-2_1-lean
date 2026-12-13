module

public import CriticalCollapse.Proofs.FrontierSEG2.Main
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.BackgroundTransfer

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set Geom NCData Elem Gcc258 LocRi191 B0 B0x287 RrChainC RrChainD
  DoubleNull GammaCe Rrx294 Ri211 Rij276

/-- Graph node P:region-i-epsilon-proposition (L2509–2513).
The same Region I witness supplies the signed weighted estimates and agrees with the given
background on its full source domain. The cutoffs are uniform in both exterior parameters. -/
theorem regionI_identifiedWeighted (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ V0 > 0,
    ∀ (Cbg : ℝ), 0 < Cbg →
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsSection3to5Background n (b0c n) Λ uIn V0 Cbg
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n)
        Ωb rb φb →
    ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let uEps := Elem.uEps ε
      let cε := cEps c ε
      let cεSq : ℝ := cε ^ 2
      let α := alphaC c
      let αε := alphaC cε
      let e₁ := 1 + αε / (2 * cεSq) - αε
      let RIε := regionIEps uIn uEps c Λ ε
      let Ω := paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      ∃ source : NonCollapsingSolutionData uEps (vCurveEps c Λ ε uEps) ε Λ,
        source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ source.domainEps = RIε ∧
        EqOn source.OmegaSq Ω source.domain ∧
        EqOn source.radius r source.domain ∧
        EqOn source.phi φ source.domain ∧
        HasCenterData source.domain (phiCenterLog c) source.OmegaSq source.radius source.phi ∧
        HasCenterData RIε (phiCenterLog cε) source.OmegaEpsSq source.radiusEps source.phiEps ∧
        (∀ v, (uEps, v) ∈ RIε →
          source.OmegaSq (uEps, v) = paperLapse n Ωb (uEps, v) ∧
          source.radius (uEps, v) = rb (toUV n (uEps, v)) ∧
          source.phi (uEps, v) = φb (toUV n (uEps, v))) ∧
        let Ω2ε := source.OmegaEpsSq
        let rε := source.radiusEps
        let φε := source.phiEps
        (∀ p ∈ RIε,
          partialV RIε rε p ∈ Icc (1/4 : ℝ) (3/4) ∧
          -partialU RIε rε p ∈ Icc (1/4 : ℝ) (3/4)) ∧
        (∀ v, (uEps, v) ∈ RIε →
          let p := (uEps, v)
          Real.log (Model2.renormLapse RIε Ω2ε rε p) - Real.log (garfinkleGamma cε p) =
            (1 - ε)^2 *
              (Real.log (Model2.renormLapse source.domain source.OmegaSq source.radius p) -
                Real.log (garfinkleGamma c p))) ∧
          (∀ p ∈ RIε,
            let φtε : ℝ × ℝ → ℝ := fun q => φε q - garfinklePhi cε q
            let γε : ℝ × ℝ → ℝ := Model2.renormLapse RIε Ω2ε rε
            let γGε := garfinkleGamma cε
            let lΩε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2ε q)
            let lΩGε : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 cε q)
            let L := logLapseError Ω2ε cε
            let active := fun (h : ℝ → ℝ) v => if uEps < v then h v else 0
            let backgroundSlope := partialV source.domain source.radius
            let H := fun v => ε * (2 - ε) * Real.log (2 * backgroundSlope (uEps, v))
            let H₁ := fun v => ε * (2 - ε) *
              (partialV source.domain backgroundSlope (uEps, v) / backgroundSlope (uEps, v))
            let H₂ := fun v => ε * (2 - ε) *
              (partialV source.domain (partialV source.domain backgroundSlope) (uEps, v) /
                backgroundSlope (uEps, v) -
                (partialV source.domain backgroundSlope (uEps, v) / backgroundSlope (uEps, v))^2)
            let H₃ := derivWithin H₂ (Icc uEps (vCurveEps c Λ ε uEps))
            let h₀ := active H p.2
            let h₁ := active H₁ p.2
            let h₂ := active H₂ p.2
            let h₃ := active H₃ p.2
            |partialV RIε L p - h₁| ≤
              C * |p.1| ^ ((1 - cεSq) * (3 + 2*cεSq) / 2) * Real.sqrt |p.1 / p.2| ∧
            |partialV RIε L p - h₁| ≤
              C * rε p * |p.1| ^ (cεSq + 1 / 2) * |p.2| ^ (-cεSq - 1 / 2) ∧
            |partialV RIε (partialV RIε L) p + Λ / 2 - h₂| ≤
              C * |p.1 / p.2| ^ (cεSq + 1) ∧
            |partialV RIε (partialV RIε (partialV RIε L)) p - h₃| ≤
              C * |p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq - 2) ∧
            |GarfExact.lapse cε p * (Real.exp (L p - h₀) - 1)| ≤
              C * rε p * |p.1| ^ (2 * cεSq + 1 / 2) * |p.2| ^ (-2 * cεSq + 1 / 2) ∧
            |h₀| ≤ C * ε * |uEps| ^ (2 - α) ∧
            |h₁| ≤ C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1) ∧
            |h₂| ≤ C * ε * (|uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) +
              rε p ^ 2 * |uEps / p.2| ^ (2 * c ^ 2 + 2)) ∧
            |h₃| ≤ C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3) ∧
            |γε p - γGε p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |γGε p|) ∧
            C⁻¹ * |γGε p| ≤ |γε p| ∧ |γε p| ≤ C * |γGε p| ∧
            |rε p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - αε) / 2) * |p.2 - p.1|) ∧
            C⁻¹ * (|p.1| - |p.2|) ≤ rε p ∧ rε p ≤ C * (|p.1| - |p.2|) ∧
            |partialV RIε rε p - partialV RIε garfinkleR p| ≤
              C * (rε p ^ 2 * |p.1 / p.2| ^ (cεSq)) ∧
            |partialV RIε rε p - partialV RIε garfinkleR p| ≤ C * |p.1| ^ (2 - αε) ∧
            |partialU RIε rε p - partialU RIε garfinkleR p| ≤
              C * min (rε p ^ 2 * |p.1 / p.2| ^ (cεSq)) (rε p * |p.1|) ∧
            |rε p - garfinkleR p| ≤
              C * min (rε p ^ 3 * |p.1 / p.2| ^ (cεSq)) (rε p ^ 2 * |p.1|) ∧
            (∫ v' in p.1..p.2, partialV RIε φtε (p.1, v') ^ 2) +
                (∫ u' in p.1..min p.2 uEps, partialU RIε φtε (u', p.2) ^ 2) ≤
              C * (rε p * |p.1| ^ (2 - αε + αε * ((1 - cεSq) / cεSq))) ∧
            |Real.log (γε p) - Real.log (γGε p)| ≤ C * |p.1| ^ (2 - αε) ∧
            C⁻¹ * |p.1 / p.2| ^ (cεSq) ≤ Ω2ε p ∧ Ω2ε p ≤ C * |p.1 / p.2| ^ (cεSq) ∧
            C⁻¹ * |p.1 / p.2| ^ (cεSq) ≤ γε p ∧ γε p ≤ C * |p.1 / p.2| ^ (cεSq) ∧
            |φtε p| ≤ C * (rε p * |p.1| ^ (e₁)) ∧
            |partialU RIε φtε p| ≤ C * |p.1| ^ (e₁) ∧
            |partialV RIε φtε p| ≤
              C * (|p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq) + |p.1| ^ (e₁)) ∧
            |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
              C * (|p.1| ^ ((3 / 2 : ℝ) + αε / (2 * cεSq) - αε) /
                  |p.2| ^ (1 / 2 : ℝ)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1)
                  else 0) ∧
            |partialU RIε lΩε p - partialU RIε lΩGε p| ≤ C * |p.1| ^ (e₁) ∧
            |partialV RIε Ω2ε p| ≤ C * (|p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε rε)) p| ≤
              C * |p.1 / p.2| ^ (cεSq + 1) ∧
            |partialU RIε (partialU RIε (partialV RIε rε)) p| ≤
              C * |p.1 / p.2| ^ (cεSq) ∧
            |partialV RIε (partialV RIε rε) p| ≤ C * (rε p * |p.1 / p.2| ^ (cεSq + 1)) ∧
            |partialU RIε (partialU RIε rε) p| ≤ C * |p.1| ∧
            |φtε p| ≤
              C * min (rε p ^ 3 * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq - (1 / 2 : ℝ)))
                (rε p ^ 2 * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq + (1 / 2 : ℝ))) ∧
            |partialU RIε φtε p| ≤
              C * min (rε p ^ 2 * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq - (1 / 2 : ℝ)))
                (rε p * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq + (1 / 2 : ℝ))) ∧
            |partialV RIε φtε p| ≤
              C * (rε p ^ 2 * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                |p.2| ^ (-cεSq - (1 / 2 : ℝ))) ∧
            |partialU RIε (partialV RIε φtε) p| ≤
              C * (rε p * |p.1| ^ (cεSq - (1 / 2 : ℝ)) *
                |p.2| ^ (-cεSq - (1 / 2 : ℝ))) ∧
            |partialV RIε lΩε p - partialV RIε lΩGε p| ≤
              C * (rε p * |p.1| ^ (cεSq + (1 / 2 : ℝ)) *
                  |p.2| ^ (-cεSq - (1 / 2 : ℝ))) +
                (if uEps < p.2 then C * ε * rε p * |uEps / p.2| ^ (c ^ 2 + 1) else 0) ∧
            |Ω2ε p - garfinkleOmega2 cε p| ≤
              C * (rε p * |p.1| ^ (2 * cεSq + (1 / 2 : ℝ)) *
                  |p.2| ^ (-2 * cεSq + (1 / 2 : ℝ))) +
                (if uEps < p.2 then C * ε * |uEps| ^ (2 - α) * |p.1 / p.2| ^ (cεSq)
                  else 0) ∧
            |partialV RIε (partialV RIε φtε) p| ≤
              C * (rε p * |p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε φtε)) p| ≤
              C * (|p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 1)) ∧
            |partialU RIε (partialV RIε (partialV RIε lΩε)) p -
                partialU RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
              C * (|p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 1)) ∧
            |partialV RIε (partialV RIε lΩε) p - partialV RIε (partialV RIε lΩGε) p +
                Λ / 2| ≤
              C * |p.1 / p.2| ^ (cεSq + 1) +
                (if uEps < p.2 then
                  C * ε * (|uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) +
                    rε p ^ 2 * |uEps / p.2| ^ (2 * c ^ 2 + 2)) else 0) ∧
            |partialV RIε (partialV RIε Ω2ε) p -
                partialV RIε (partialV RIε (garfinkleOmega2 cε)) p| ≤
              C * |p.1 / p.2| ^ (2 * cεSq + (3 / 2 : ℝ)) +
                (if uEps < p.2 then
                  C * |p.1 / p.2| ^ (cεSq : ℝ) *
                    (ε * (|uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 2 : ℝ) +
                        rε p ^ (2 : ℕ) * |uEps / p.2| ^ (2 * c ^ 2 + 2 : ℝ)) +
                      |p.2| ^ (-1 : ℝ) *
                        (ε * |uEps| ^ (c ^ 2 + 2 : ℝ) * |p.2| ^ (-c ^ 2 - 1 : ℝ)) +
                      |p.2| ^ (-2 : ℝ) * (ε * |uEps| ^ (2 - α : ℝ)))
                else (0 : ℝ)) ∧
            |partialV RIε (partialV RIε (partialV RIε rε)) p| ≤
              C * (|p.1| ^ (cεSq + 2) * |p.2| ^ (-cεSq - 2)) ∧
            (p.1 < p.2 →
              |partialU RIε (partialV RIε (partialV RIε (partialV RIε
                  (fun q => Real.sqrt (rε q) * φtε q)))) p| ≤
                C * (rε p ^ (-(1 / 2) : ℝ) * |p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq - 2))) ∧
            |partialU RIε (partialV RIε (partialV RIε (partialV RIε
                (fun q => lΩε q - lΩGε q)))) p| ≤
              C * |p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 2) ∧
            |partialV RIε (partialV RIε (partialV RIε φtε)) p| ≤
              C * (|p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq - 2)) ∧
            |partialV RIε (partialV RIε (partialV RIε lΩε)) p -
                partialV RIε (partialV RIε (partialV RIε lΩGε)) p| ≤
              C * (|p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq - 2)) +
                (if uEps < p.2 then C * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3)
                  else 0)) := by
  obtain ⟨UB, hUB, transfer⟩ := Cond.frozenRegionI_background_to_skeleton n hn Λ hΛ
  obtain ⟨UW, hUW, e, he, hcap, C, hC, weighted⟩ :=
    FrontierSEG2.regionIEpsilonProposition_existenceAndWeightedC3 n hn Λ hΛ
  refine ⟨min UB UW, lt_min hUB hUW, e, he, hcap, C, hC, ?_⟩
  intro uIn hu V0 _ Cbg _ Ωb rb φb hBg ε hε
  have within {X : ℝ} (hX : min UB UW ≤ X) : uIn ∈ Ico (-X) 0 :=
    ⟨(neg_le_neg hX).trans hu.1, hu.2⟩
  obtain ⟨V, hV, Ωs, rs, φs, hSol, hCentre, _⟩ :=
    transfer uIn (within (min_le_left _ _)) hBg
  obtain ⟨S, hB, hD, hCs, hCe, _, hSlopes, hCone, hWeighted⟩ :=
    weighted uIn (within (min_le_right _ _)) V hV Ωs rs φs hSol hCentre ε hε
  have hc := (b0Par_c_pos n hn).ne'
  have hAgree := Cond.frozenRegionI_source_eq hc hΛ hBg
    (hB ▸ gtContU_solution_two S.solution) (hB ▸ hCs)
  rw [Cond.frozenRegionI_eq_regionK hc, ← hB] at hAgree
  refine ⟨S, hB, hD, fun p hp => (hAgree p hp).1, fun p hp => (hAgree p hp).2.1,
    fun p hp => (hAgree p hp).2.2, hCs, hCe, ?_, hSlopes, hCone, hWeighted⟩
  intro v hv
  exact hAgree _ (S.cone v ⟨hv.2.2.1, hv.2.2.2⟩)

end CriticalCollapse.RIBridge
