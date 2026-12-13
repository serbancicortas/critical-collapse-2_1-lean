module

public import CriticalCollapse.Proofs.RIBridge.IdentifiedWeighted
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.WeightedMonotonicity
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripMatching
public import CriticalCollapse.Proofs.RrChainA.CurveComparison

@[expose] public section

namespace CriticalCollapse.RIBridge

open Set MeasureTheory Elem B0 B0x287 NCData DoubleNull GammaCe Ri211 Rij276 Cond

/-- Graph node P:region-i-epsilon-proposition (L2509–2513).
The slope margins and signed weighted estimates hold on the identified
frozen witness by uniqueness for the prescribed terminal data. -/
theorem regionI_weightedOnFrozen {c Λ uIn ε CW CF C : ℝ}
    (hΛ : Λ < 0) (hε : 0 < ε) (hcε : cEps c ε ≠ 0)
    (hWC : CW ≤ C) (hCF : 0 < CF) (hFC : CF ≤ C) :
    let uEps := Elem.uEps ε
    let cε := cEps c ε
    let cεSq : ℝ := cε ^ 2
    let α := alphaC c
    let αε := alphaC cε
    let e₁ := 1 + αε / (2 * cεSq) - αε
    let RIε := regionIEps uIn uEps c Λ ε
    ∀ source reference : NonCollapsingSolutionData uEps (vCurveEps c Λ ε uEps) ε Λ,
      source.domain = reference.domain →
      source.domainEps = RIε → reference.domainEps = RIε →
      uIn < uEps →
      EqOn reference.radius source.radius reference.domain →
      HasCenterData RIε (phiCenterLog cε) source.OmegaEpsSq source.radiusEps source.phiEps →
      HasCenterData RIε (phiCenterLog cε) reference.OmegaEpsSq reference.radiusEps reference.phiEps →
      (∀ w ∈ Icc uEps (vCurveEps c Λ ε uEps),
        source.radiusEps (uEps,w) = reference.radius (uEps,w) ∧
        source.phiEps (uEps,w) = (1-ε) * reference.phi (uEps,w)) →
      FrozenRegionIWeightedNull c Λ uIn ε CF source.OmegaEpsSq source.radiusEps source.phiEps →
      (∀ p ∈ RIε,
        partialV RIε reference.radiusEps p ∈ Icc (1/4 : ℝ) (3/4) ∧
        -partialU RIε reference.radiusEps p ∈ Icc (1/4 : ℝ) (3/4)) →
      (let Ω2ε := reference.OmegaEpsSq
        let rε := reference.radiusEps
        (∀ p ∈ RIε,
          let lΩε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2ε q)
          let lΩGε : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 cε q)
          let L := logLapseError Ω2ε cε
          let active := fun (h : ℝ → ℝ) v => if uEps < v then h v else 0
          let backgroundSlope := partialV reference.domain reference.radius
          let H := fun v => ε * (2 - ε) * Real.log (2 * backgroundSlope (uEps, v))
          let H₁ := fun v => ε * (2 - ε) *
            (partialV reference.domain backgroundSlope (uEps, v) / backgroundSlope (uEps, v))
          let H₂ := fun v => ε * (2 - ε) *
            (partialV reference.domain (partialV reference.domain backgroundSlope) (uEps, v) /
              backgroundSlope (uEps, v) -
              (partialV reference.domain backgroundSlope (uEps, v) / backgroundSlope (uEps, v))^2)
          let H₃ := derivWithin H₂ (Icc uEps (vCurveEps c Λ ε uEps))
          let h₀ := active H p.2
          let h₁ := active H₁ p.2
          let h₂ := active H₂ p.2
          let h₃ := active H₃ p.2
          |partialV RIε L p - h₁| ≤
            CW * |p.1| ^ ((1 - cεSq) * (3 + 2*cεSq) / 2) * Real.sqrt |p.1 / p.2| ∧
          |partialV RIε L p - h₁| ≤
            CW * rε p * |p.1| ^ (cεSq + 1 / 2) * |p.2| ^ (-cεSq - 1 / 2) ∧
          |partialV RIε (partialV RIε L) p + Λ / 2 - h₂| ≤
            CW * |p.1 / p.2| ^ (cεSq + 1) ∧
          |partialV RIε (partialV RIε (partialV RIε L)) p - h₃| ≤
            CW * |p.1| ^ (cεSq + 1) * |p.2| ^ (-cεSq - 2) ∧
          |GarfExact.lapse cε p * (Real.exp (L p - h₀) - 1)| ≤
            CW * rε p * |p.1| ^ (2 * cεSq + 1 / 2) * |p.2| ^ (-2 * cεSq + 1 / 2) ∧
          |h₀| ≤ CW * ε * |uEps| ^ (2 - α) ∧
          |h₁| ≤ CW * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 1) ∧
          |h₂| ≤ CW * ε * (|uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2) +
            rε p ^ 2 * |uEps / p.2| ^ (2 * c ^ 2 + 2)) ∧
          |h₃| ≤ CW * ε * |uEps| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 3) ∧
          |partialU RIε (partialV RIε (partialV RIε (partialV RIε
              (fun q => lΩε q - lΩGε q)))) p| ≤
            CW * |p.1| ^ (cεSq) * |p.2| ^ (-cεSq - 2))) →
      let Ω2ε := source.OmegaEpsSq
      let rε := source.radiusEps
      let φε := source.phiEps
      (∀ p ∈ RIε,
        partialV RIε rε p ∈ Icc (1/4 : ℝ) (3/4) ∧
        -partialU RIε rε p ∈ Icc (1/4 : ℝ) (3/4)) ∧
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
  intro t ce ceSq α αe e₁ D S T hBT hSD hTD ht hRadius hSC hTC hTrace hFrozen hSlope hSigned
  have hSol : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps :=
    hSD ▸ S.solutionEps
  obtain ⟨hO, hR, _⟩ := mainNoncollapsing_regionIMatching_of_source hΛ (uEps_neg hε) ht.le
    T hTD hSol hSC hTC (eqOn_refl T.radius T.domain) (eqOn_refl T.phi T.domain) hTrace
  have dv {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) : EqOn (partialV D f) (partialV D g) D :=
    fun _ hp => partialV_congr h hp
  have du {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) : EqOn (partialU D f) (partialU D g) D :=
    fun _ hp => partialU_congr h hp
  have rbv {f g : ℝ × ℝ → ℝ} (h : EqOn f g T.domain) :
      EqOn (partialV S.domain f) (partialV T.domain g) T.domain := by
    rw [hBT]
    exact fun _ hp => partialV_congr h hp
  have rB : EqOn S.radius T.radius T.domain := hRadius.symm
  have rB₁ := rbv rB
  have rB₂ := rbv rB₁
  have rB₃ := rbv rB₂
  have coneMem (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε t)) := T.cone v hv
  have hCon₃ : EqOn
      (fun v => ε * (2 - ε) *
        (partialV S.domain (partialV S.domain (partialV S.domain S.radius)) (t,v) /
          partialV S.domain S.radius (t,v) -
          (partialV S.domain (partialV S.domain S.radius) (t,v) /
            partialV S.domain S.radius (t,v))^2))
      (fun v => ε * (2 - ε) *
        (partialV T.domain (partialV T.domain (partialV T.domain T.radius)) (t,v) /
          partialV T.domain T.radius (t,v) -
          (partialV T.domain (partialV T.domain T.radius) (t,v) /
            partialV T.domain T.radius (t,v))^2))
      (Icc t (vCurveEps c Λ ε t)) := by
    intro v hv
    simp only [rB₁ (coneMem v hv), rB₂ (coneMem v hv), rB₃ (coneMem v hv)]
  have hL : EqOn (logLapseError S.OmegaEpsSq ce) (logLapseError T.OmegaEpsSq ce) D :=
    fun p hp => by simp only [logLapseError, hO hp]
  have hlog : EqOn
      (fun q => Real.log (S.OmegaEpsSq q) - Real.log (garfinkleOmega2 ce q))
      (fun q => Real.log (T.OmegaEpsSq q) - Real.log (garfinkleOmega2 ce q)) D :=
    fun p hp => by simp only [hO hp]
  refine ⟨?_, ?_⟩
  · intro p hp
    simpa only [dv hR hp, du hR hp] using hSlope p hp
  intro p hp
  have hD : regionIEpsSet c Λ uIn ε = D := frozenRegionIEps_eq c Λ uIn ε
  have hRe : 0 ≤ S.radiusEps p := (hSC.1 p hp).1
  have hw₀ := frozenWeightedNull_mono hCF hFC hε
    (fun q hq => (hSC.1 q (hD ▸ hq)).1) hFrozen
  unfold FrozenRegionIWeightedNull at hw₀
  rw [hD] at hw₀
  have hw := hw₀ p hp
  have hClip := frozenIncomingEnergy_eq_clipped
    (D := D) (f := fun q => S.phiEps q - garfinklePhi ce q) hp.2.2.1 hp.2.1
    (fun _ hq => hq.2.1)
  dsimp only at hw
  simp only [show uEpsVal ε = t from rfl, ← show ce = (1-ε)*c from rfl, hClip] at hw
  have hs := hSigned p hp
  dsimp only at hs ⊢
  by_cases hActive : t < p.2
  case' pos =>
    have hMono : vCurveEps c Λ ε p.1 ≤ vCurveEps c Λ ε t := by
      rw [RrChainA.rrP_curveFormula hcε, RrChainA.rrP_curveFormula hcε]
      have ht₀ := uEps_neg hε
      have habs : |t| ≤ |p.1| := by
        rw [abs_of_neg ht₀, abs_of_neg (hp.2.1.trans_lt ht₀)]
        exact neg_le_neg hp.2.1
      exact neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity))
        (RrChainA.rrP_curveCoefficient_pos hΛ).le)
    have hv : p.2 ∈ Icc t (vCurveEps c Λ ε t) :=
      ⟨hActive.le, hp.2.2.2.trans hMono⟩
    have hDer := derivWithin_congr hCon₃ (hCon₃ hv)
    simp only [ite_eq_left hActive] at hs hw ⊢
    simp only [← dv hL hp, ← dv (dv hL) hp, ← dv (dv (dv hL)) hp, ← hL hp,
      ← du (dv (dv (dv hlog))) hp, ← hR hp, ← hDer,
      ← rB₁ (coneMem _ hv), ← rB₂ (coneMem _ hv), ← rB₃ (coneMem _ hv)] at hs
  case' neg =>
    simp only [ite_eq_right hActive] at hs hw ⊢
    simp only [← dv hL hp, ← dv (dv hL) hp, ← dv (dv (dv hL)) hp, ← hL hp,
      ← du (dv (dv (dv hlog))) hp, ← hR hp] at hs
  all_goals
    obtain ⟨w₁,w₂,w₃,w₄,w₅,w₆,w₇,w₈,w₉,w₁₀,w₁₁,w₁₂,w₁₃,w₁₄,w₁₅,w₁₆,
      w₁₇,w₁₈,w₁₉,w₂₀,w₂₁,w₂₂,w₂₃,w₂₄,w₂₅,w₂₆,w₂₇,w₂₈,w₂₉,w₃₀,
      w₃₁,w₃₂,w₃₃,w₃₄,w₃₅,w₃₆,w₃₇,w₃₈,w₃₉,w₄₀,w₄₁⟩ := hw
    obtain ⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇,s₈,s₉,s₁₀⟩ := hs
    refine ⟨s₁.trans ?_, s₂.trans ?_, s₃.trans ?_, s₄.trans ?_, s₅.trans ?_,
      s₆.trans ?_, s₇.trans ?_, s₈.trans ?_, s₉.trans ?_,
      w₁,w₂,w₃,w₄,w₅,w₆,w₇,w₈,w₉,w₁₀,w₁₁,w₁₂,w₁₃,w₁₄,w₁₅,w₁₆,
      w₁₇,w₁₈,w₁₉,w₂₀,w₂₁,w₂₂,w₂₃,w₂₄,w₂₅,w₂₆,w₂₇,w₂₈,w₂₉,w₃₀,
      w₃₁,w₃₂,w₃₃,w₃₄,w₃₅,w₃₆,w₃₇,w₃₈,w₃₉,s₁₀.trans ?_,w₄₀,w₄₁⟩
    all_goals gcongr

end CriticalCollapse.RIBridge
