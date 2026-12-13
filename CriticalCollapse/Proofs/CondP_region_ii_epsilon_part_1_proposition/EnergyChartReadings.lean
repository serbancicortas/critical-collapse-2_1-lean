module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.EnergyCoordinates
public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section
namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 Elem NCData RiiEps MiscBGB EpsChainB O2Chain

/-- The two logarithms in the physical bootstrap read exactly the common-chart
logarithms of the landed energy theorem, including on the closed matching edge. -/
theorem firstStrip_energyChartReadings {n : ℕ} (hn : 4 ≤ n) {Λ a ε : ℝ} (hΛ : Λ < 0)
    (ha : a ∈ Ico (-bgSourceCutoff hn hΛ) 0) (he : 0 < ε) (he16 : ε ≤ 1/16)
    (ht : a < uEps ε) {V₀ : ℝ} (hV : 0 < V₀) {Ωb rb φb : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb)
    (hc : HasCenterData (b0D a) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n)) :
    let c := b0c n
    let d := cEps c ε
    let t := uEps ε
    let vc := vCurveEps c Λ ε
    let S := {p : ℝ × ℝ | p.1 ∈ Icc a t ∧ vc p.1 ≤ p.2 ∧ p.2 ≤ vc t}
    let D := regionIEps a t c Λ ε ∪ S
    let Db := b0D a
    let T := firstStripSourceDomain n Λ a ε
    let inv := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
    let O := bgCommonLapse hn hΛ a
    let R := bgSourceRadius hn hΛ a ∘ inv
    let P := bgSourceScalar hn hΛ a ∘ inv
    let μ := fun y : ℝ => ((1-c^2)/(1-d^2))*|y|^(2*(n:ℝ)*(d^2-c^2))
    ∀ (Ωe re φe : ℝ × ℝ → ℝ), D ⊆ Db → IsDoubleNullSolution 3 Λ D Ωe re φe →
      let Oe := fun q => Ωe (inv q)*derivWithin (b0vOfV n) (Iio 0) q.2
      let Re := re ∘ inv
      let Pe := φe ∘ inv
      UniqueDiffOn ℝ T ∧ ContDiffOn ℝ 1 Pe T ∧ ContDiffOn ℝ 1 φb T ∧ EqOn φb P T ∧
      ∀ p ∈ S,
        let q := toUV n p
        let rv := partialV T R q
        let rve := partialV T Re q
        Oe q/rve = Model2.renormLapse D Ωe re p ∧
        O q/rv = Model2.renormLapse Db (paperLapse n Ωb) (rb ∘ toUV n) p ∧
        μ q.2*rve = chartVPartial (RrChainC.firstStripIndex c ε) (d^2) D re p ∧
        rv = chartVPartial n (c^2) Db (rb ∘ toUV n) p := by
  intro c d t vc S D Db T inv O R P μ Ωe re φe hDB hse Oe Re Pe
  have hd : d ≠ 0 := mul_ne_zero (by linarith only [he16] : 1-ε ≠ 0) (b0Par_c_pos n hn).ne'
  have ht0 := uEps_neg he
  have htV := vCurveEps_neg c Λ ε t hΛ hd ht0
  have hT : T = firstStripCommonDomain n c Λ ε a := by
    ext q
    rw [firstStripCommonDomain_iff (by omega : 1 ≤ n) hΛ he hd]
    simp only [T,c,firstStripSourceDomain,sourceStripEndpoint,sourceConeCutoff,uEps,
      Eps290.vCurveEps_eq_vCurve,NCData.cEps,b0Vchart,mem_ofPred_eq,mem_Icc,and_assoc]
  let r₀ := bgSourceRadius hn hΛ a
  let O₀ := bgSourceLapse hn hΛ a
  let P₀ := bgSourceScalar hn hΛ a
  have hcanon := bgSource_solution hn hΛ a ha
  have hB := hcanon.1 3 (by decide)
  have hbD := Model2.isDoubleNullSolution_mono hB hDB hse.2.1
  have pull := firstStrip_epsilon_solution_pullback hn (b0Par_c_sq n hn) hΛ he he16 ht
    (by decide : 2 ≤ 3)
  obtain ⟨hE,Te⟩ := pull Ωe re φe hse
  obtain ⟨hBg,Tb⟩ := pull O₀ r₀ P₀ hbD
  have hId := Prio12.rr64A_standingBackgroundNegative hn hΛ ha hV hs hc
  have hr : EqOn (rb ∘ toUV n) r₀ Db := fun p hp => (hId p hp).2.1
  have hφ : EqOn φb P T := by
    rintro q hq
    obtain ⟨p,hp,rfl⟩ := hT ▸ hq
    have hneg : p.2 < 0 := hp.2.2.trans_lt htV
    change φb (toUV n p) = P₀ (p.1,b0vOfV n (b0Vchart n p.2))
    rw [(background_power_chart 2 hn).leftInvOn (mem_Iio.mpr hneg)]
    exact (hId p (hDB (Or.inr hp))).2.2
  have hP : ContDiffOn ℝ 1 P T := hT.symm ▸ hBg.2.2.2.2.1.of_le (by norm_num)
  refine ⟨hT.symm ▸ hE.2.1,hT.symm ▸ hE.2.2.2.2.1.of_le (by norm_num),hP.congr hφ,hφ,?_⟩
  intro p hp q rv rve
  have hpD : p ∈ D := Or.inr hp
  have hpB := hDB hpD
  have hneg := hp.2.2.trans_lt htV
  have hu := Model2.partialV_subset hDB hse.2.1 hpD
    (hB.2.2.2.1.differentiableOn (by norm_num) p hpB)
  have hr' : partialV D r₀ p = partialV Db (rb ∘ toUV n) p :=
    hu.trans (Calc.partialV_congr hr hpB).symm
  have jEq := firstStrip_own_chart_jacobian (eps := ε) hn hneg
  have hm : RrChainC.firstStripIndex c ε = nEps n ε := by
    simp only [RrChainC.firstStripIndex,nEps,cEps,mul_pow,c,b0Par_c_sq n hn]
  obtain ⟨_,_,_,_,her,_,heg⟩ := Te p hp
  obtain ⟨_,_,_,_,hbr,_,hbg⟩ := Tb p hp
  have hg : O q/rv = O₀ p / partialV D r₀ p := by
    dsimp only [rv]; rw [hT]; exact hbg
  have hslope : rv = (2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1))*partialV D r₀ p := by
    dsimp only [rv]; rw [hT]; exact hbr
  have heslope : rve = (2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1))*partialV D re p := by
    dsimp only [rve]; rw [hT]; exact her
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [rve]; rw [hT]; exact heg
  · exact hg.trans (congrArg₂ (·/·) (hId p hpB).1.symm hr')
  · rw [heslope,← mul_assoc]
    change (μ q.2*(2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1)))*_ = _
    rw [show μ q.2 = vEpsFactor n ε q.2 from (firstStrip_differenceMultiplier_eq hn ε _).symm]
    change _ = (2*RrChainC.firstStripIndex c ε*|p.2|^(d^2))*_
    rw [hm]
    exact congrArg (· * partialV D re p) jEq
  · rw [hslope,hr']
    change (2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1))*_ = _
    rw [background_chart_power_weight hn]
    rfl

end CriticalCollapse.Cond
