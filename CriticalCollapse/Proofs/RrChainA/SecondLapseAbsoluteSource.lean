module

public import CriticalCollapse.Proofs.RrChainA.SecondLapsePhysicalSource
public import CriticalCollapse.Proofs.RrChainA.AnomalyAbsoluteIntegral

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact NCData Elem Ri211 Ria279 Riabc272 Rij276 MiscBGB Rrx294 GammaCe

/-- R63B-4 K5e and RR-63-B, the second physical lapse correction
with the absolute anomaly integral and its uniform bound. -/
theorem r63b4_secondLapseAbsolute_source {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0, e ≤ 1/(200*(n : ℝ)^2) ∧
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ U →
    ∀ eps : ℝ, 0 < eps → eps < e → uIn < uEps eps →
    let a := uEps eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∃ D : NonCollapsingSolutionData a (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      (∀ v, (a,v) ∈ G →
        D.radiusEps (a,v) = bgSourceRadius hn hΛ uIn (a,v) ∧
        D.phiEps (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (a,v))) ∧
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let h₁ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h₂ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/
            partialV D.domain D.radius (a,v))^2)
      let A₀ := fun v => ∫ w in a..v, |h₁ w|
      (∀ v ∈ Icc a (epsilonSeam c Λ eps),
        (∫ w in a..v, h₁ w) = H v ∧ A₀ v = H v ∧ 0 ≤ A₀ v ∧
          A₀ v ≤ C*eps*|a|^(2-c^2*(c^2+1))) ∧
      ∀ p ∈ G,
        let X := |p.1|/|p.2|
        |partialV G (partialV G D.OmegaEpsSq) p-partialV G (partialV G (lapse ce)) p| ≤
          C*X^(2*ce^2+3/2)+C*X^(ce^2)*
            (if a < p.2 then |h₂ p.2|+|h₁ p.2|/|p.2|+A₀ p.2/|p.2|^2 else 0) := by
  obtain ⟨A,hA,UA,hUA,_,HA⟩ := r63b4_absoluteSeamIntegral hn hΛ
  obtain ⟨B,hB,UB,hUB,e,he,hcap,HB⟩ := r63b4_secondLapsePhysical_source hn hΛ
  let C := max A B
  have hC : 0 < C := hA.trans_le (le_max_left _ _)
  refine ⟨C,hC,min UA UB,lt_min hUA hUB,e,he,hcap,?_⟩
  intro c hc uIn hu hU eps he₀ he' hi a G ce
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := (he'.le.trans hcap).trans
    ((div_le_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).2
      (by nlinarith only [hnR,sq_nonneg ((n:ℝ)-4)]))
  have ha := uEps_neg he₀
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he₀.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  obtain ⟨D,hDB,hDG,hDBc,hdD,hConeD,hRows⟩ :=
    HB c hc uIn hu (hU.trans (min_le_right _ _)) eps he₀ he' hi
  have hAbs := HA c uIn a (epsilonSeam c Λ eps) eps hc hu (hU.trans (min_le_left _ _))
    he₀.le (he16.trans (by norm_num)) D hDB hDBc
  refine ⟨D,hDB,hDG,hDBc,hdD,hConeD,?_⟩
  intro H h₁ h₂ A₀
  refine ⟨?_,?_⟩
  · intro v hv
    obtain ⟨hh,hn,hb⟩ := hAbs v hv
    have hEq : A₀ v = H v := hh
    refine ⟨r63b4_signedSeamIntegral D hv,hEq,by rw [hEq]; exact hn,?_⟩
    rw [hEq]
    exact hb.trans (by gcongr; exact le_max_left _ _)
  intro p hp X
  have hFit : (if a < p.2 then |h₂ p.2|+|h₁ p.2|/|p.2|+|H p.2|/|p.2|^2 else 0) =
      (if a < p.2 then |h₂ p.2|+|h₁ p.2|/|p.2|+A₀ p.2/|p.2|^2 else 0) := by
    by_cases h : a < p.2
    · have hv := (rrP_outgoingTransportSegment hΛ hce ha hp h.le).1
      obtain ⟨hh,hn,_⟩ := hAbs p.2 hv
      have hEq : A₀ p.2 = H p.2 := hh
      rw [hEq,abs_of_nonneg (show 0 ≤ H p.2 from hn)]
    · simp [h]
  have hRow := hRows p hp
  change _ ≤ B*X^(2*ce^2+3/2)+B*X^(ce^2)*
    (if a < p.2 then |h₂ p.2|+|h₁ p.2|/|p.2|+|H p.2|/|p.2|^2 else 0) at hRow
  have hPos : 0 ≤ (if a < p.2 then |h₂ p.2|+|h₁ p.2|/|p.2|+|H p.2|/|p.2|^2 else 0) := by
    split <;> positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  rw [hFit] at hRow hPos
  have hBC : B ≤ C := le_max_right _ _
  exact hRow.trans (add_le_add (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg hX _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg hX _)) hPos))

end CriticalCollapse.RrChainA
