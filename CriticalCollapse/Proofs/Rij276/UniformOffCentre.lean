module

public import CriticalCollapse.Proofs.Rij276.UniformConstants
public import CriticalCollapse.Proofs.Rij276.RadiusFirst
public import CriticalCollapse.Proofs.Rij276.Existence

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact DoubleNull

/-- Graph node RR-63A-C1, positive-radius assembly (RR-63A-CLOSE
L198–260): all fourteen quantitative clauses of the source C1 chain
hold with one C(n,|Lambda|), at one source cutoff U(n,|Lambda|), chosen
before parameters, fields and points. The weighted equation has its
natural positive-radius domain. This export retains that domain explicitly. -/
theorem rr63aC1_offCentre {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∀ c K uIn : ℝ,
      (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ →
      (∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p) →
      (∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
        partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
        φ (t,t) = phiCenterLog c t) →
      let D := regionK (c^2) K uIn
      let f := fun q => φ q-phi c q
      let δ := (1-c^2)*(3+2*c^2)/2
      ∀ p ∈ D, p.1 < p.2 →
        |f p| ≤ C*r p*|p.1|^δ ∧
        |scalarForcing D r c p| ≤ C*r p*(|p.1|/|p.2|)^(c^2) ∧
        partialU D (partialV D (weightedScalar r φ c)) p =
          scalarForcing D r c p/(2*Real.sqrt (r p)) +
          (Λ/4)*f p*Real.sqrt (r p)*Ω p - f p*partialU D r p*partialV D r p/(4*r p*Real.sqrt (r p)) ∧
        |partialU D (partialV D (weightedScalar r φ c)) p| ≤
          C*(Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2)+|p.1|^δ/Real.sqrt (r p)) ∧
        |partialU D (weightedScalar r φ c) p| ≤ C*Real.sqrt (r p)*|p.1|^δ ∧
        |partialV D (weightedScalar r φ c) p| ≤
          C*Real.sqrt (r p)*(|p.1| *(|p.1|/|p.2|)^(c^2)+|p.1|^δ) ∧
        |partialU D f p| ≤ C*|p.1|^δ ∧
        |partialV D f p| ≤ C*(|p.1| *(|p.1|/|p.2|)^(c^2)+|p.1|^δ) ∧
        |partialV D (logLapseError Ω c) p| ≤ C*|p.1|^δ*Real.sqrt (|p.1|/|p.2|) ∧
        |partialU D (logLapseError Ω c) p| ≤ C*|p.1|^δ ∧
        |partialV D Ω p| ≤ C*(|p.1|/|p.2|)^(c^2)/|p.2| ∧
        |partialU D Ω p| ≤ C*(|p.1|/|p.2|)^(c^2)/|p.1| ∧
        |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(c^2+1) ∧
        |partialU D (partialU D r) p| ≤ C*|p.1| := by
  obtain ⟨C,hC,U,hU,hcoeff⟩ := rr63aC1_uniform_constants hn hΛ
  refine ⟨C,hC,U,hU,?_⟩
  intro c K uIn hparam huIn huCut Ω r φ hs hpos hcentre D f δ p hp hlt
  have hpar := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  obtain ⟨cR,cE,cW,cU,cV,cLv,cLu,cDv,cDu,cRv,cRu,cut⟩ := hcoeff (c^2,K) hparam
  have hcut := huCut.trans cut
  have hgeo := rr63aC1_source_geometry hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre
  have hr : 0 ≤ r p := (hgeo p hp).1
  have hrad : 0 ≤ radiusConstant Λ (c^2) := by unfold radiusConstant; positivity
  obtain ⟨hW0,hCu0,hCv0,_,_,_,_⟩ := rr63aC1_constants_nonneg (Λ := Λ) hpar.1 hpar.2.1 hpar.2.2
  have cR2 : 2*radiusConstant Λ (c^2) ≤ C := by linarith only [cR,hrad]
  have cW1 : weightedConstant Λ (c^2) K ≤ C := by linarith only [cW,hW0]
  have hδ : 0 ≤ δ := by dsimp [δ]; have := hpar.2.1; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; nlinarith [sq_nonneg (c^2-3/4),hpar.1]
  have hpw : |p.1| ≤ |p.1|^δ := Real.self_le_rpow_of_le_one (abs_nonneg _) (hgeo p hp).2.2.1 hδ1
  have hrp := hpos p hp hlt
  have hS := Real.sqrt_nonneg (r p)
  have hX : 0 ≤ (|p.1|/|p.2|)^(c^2) := by positivity
  have hH : 0 ≤ |p.1|^δ := by positivity
  have h0 := (rr63aC1_c0 hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp).2
  have hF := rr63aC1_forcing hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp hlt
  have hWave := rr63aC1_weightedWave (c := c) hs (regionK_subset_D0 hpar.2.2) hp hlt hrp
  have hWB := rr63aC1_weightedBound hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp hlt
  obtain ⟨hWv,hWu⟩ := rr63aC1_weightedDerivatives hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp hlt
  have hPhi := rr63aC1_scalarFirst hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp
  have hL := rr63aC1_lapseFirst hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp hlt
  have hCr := rr63aC1_crudeLapse hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp hlt
  have hR := rr63aC1_radiusFirst hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut hs hpos hcentre p hp hlt
  refine ⟨h0.trans ?_,hF.trans ?_,hWave,hWB.trans ?_,?_,?_,hPhi.1.trans ?_,hPhi.2.trans ?_,
    hL.1.trans ?_,hL.2.trans ?_,hCr.1.trans ?_,hCr.2.trans ?_,hR.1.trans ?_,hR.2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cE hr) hH
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cR hr) hX
  · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cR2 hS) hX
    have h2 := mul_le_mul_of_nonneg_right cW1 (show 0 ≤ |p.1|^δ/Real.sqrt (r p) by positivity)
    change 2*radiusConstant Λ (c^2)*Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2) +
      weightedConstant Λ (c^2) K*|p.1|^δ/Real.sqrt (r p) ≤ _
    have h2' : weightedConstant Λ (c^2) K*|p.1|^δ/Real.sqrt (r p) ≤ C*(|p.1|^δ/Real.sqrt (r p)) := by
      convert h2 using 1; ring
    nlinarith only [h1,h2']
  · have hcoef : 0 ≤ 2*radiusConstant Λ (c^2)/(1-c^2) := by have := hpar.2.1; positivity
    have hm := mul_le_mul_of_nonneg_left hpw (mul_nonneg hcoef hS)
    have hcoefB : 2*radiusConstant Λ (c^2)/(1-c^2)+8*weightedConstant Λ (c^2) K ≤ scalarUConstant Λ (c^2) K := by
      unfold scalarUConstant
      linarith only [Real.sqrt_nonneg (energyConstant Λ (c^2) K)]
    have hm' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoefB.trans cU) hS) hH
    change |partialU D (weightedScalar r φ c) p| ≤ _
    change |partialU D (weightedScalar r φ c) p| ≤ (2*radiusConstant Λ (c^2)/(1-c^2))*Real.sqrt (r p)*|p.1|+
      8*weightedConstant Λ (c^2) K*Real.sqrt (r p)*|p.1|^δ at hWu
    nlinarith only [hWu,hm,hm']
  · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cR2 hS) hX) (abs_nonneg p.1)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cW hS) hH
    change |partialV D (weightedScalar r φ c) p| ≤ _
    change |partialV D (weightedScalar r φ c) p| ≤ 2*radiusConstant Λ (c^2)*Real.sqrt (r p)*(|p.1|/|p.2|)^(c^2)*|p.1|+
      8*weightedConstant Λ (c^2) K*Real.sqrt (r p)*|p.1|^δ at hWv
    nlinarith only [hWv,h1,h2]
  · exact mul_le_mul_of_nonneg_right cU hH
  · have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cR2 (abs_nonneg p.1)) hX
    have h2 := mul_le_mul_of_nonneg_right cV hH
    change 2*radiusConstant Λ (c^2)*|p.1| *(|p.1|/|p.2|)^(c^2)+scalarVConstant Λ (c^2) K*|p.1|^δ ≤ _
    nlinarith only [h1,h2]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cLv hH) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right cLu hH
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cDv hX) (abs_nonneg _)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cDu hX) (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cRv hr) (by positivity)
  · exact mul_le_mul_of_nonneg_right cRu (abs_nonneg _)

end CriticalCollapse.Rij276
