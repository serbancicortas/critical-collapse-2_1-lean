module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripCurveScalarError
public import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities
public import CriticalCollapse.Proofs.Loc4b.D1Unique

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set NCData DoubleNull Elem EpsChainB

/-- RR-64-B1 (RR64B-CLOSE §3.4). The two moving matching-curve flux
bounds on a covered subset of the first strip. The within-domain
scalar derivatives are identified using the common ambient development,
so the estimate is available before covering the whole first strip. -/
theorem rr64b1_coveredBoundaryEnergy_uniform
    (n Λ A : ℝ) (hn : 4 ≤ n) (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E₀ > 0, ∃ B > 0,
      ∀ c : ℝ, c^2 = 1-1/(2*n) → ∀ eps ∈ Ioo (0:ℝ) E₀,
      let t := uEps eps
      let ce := cEps c eps
      let a := ce^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC ce
      let K := (curveCoeffEps c Λ eps)^b
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI ce Λ uIn
      let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
      ∀ {D P : Set (ℝ × ℝ)}, D ⊆ S → D ⊆ P → RI ⊆ P →
      (∀ u ∈ Icc uIn t, (u,vCurve ce Λ u) ∈ D ∩ RI) →
      let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' D
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      let Φ := phiA ce Λ θC φC
      let ψ := fun q => φ (w q)-Φ (w q)
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData ce Λ uIn RI A Ω r φ →
      UniqueDiffOn ℝ D → ContDiffOn ℝ 1 φ P →
      ∀ p ∈ E,
      (∫ V in VC p.1..p.2, (partialV E ψ (uC V,V))^2) ≤ B*|p.1|^(2+(4*m-1)/(4*m^2)) ∧
      (∫ u in p.1..uC p.2, |u|^a*(partialU E ψ (u,VC u))^2) ≤ B*|p.1|^((5*m-1)/(2*m^2)) := by
  obtain ⟨UT,hUT,ET,hET,L,hL,HT⟩ := firstStrip_sourceTraces_uniform n Λ A hn hΛ hA
  obtain ⟨UB,hUB,EB,hEB,B,hB,HB⟩ := firstStrip_curveBoundaryFlux_uniform n Λ A hn hΛ hA
  obtain ⟨EW,hEW,_,HW⟩ := firstStrip_perturbedIndexWindow n hn
  let U := min UT UB
  let E₀ := min ET (min EB EW)
  refine ⟨U,lt_min hUT hUB,E₀,lt_min hET (lt_min hEB hEW),B,hB,?_⟩
  intro c hc eps he t ce a b m β K VC uC uIn huIn Ω r φ RI S D P hDS hDP hRIP hCurve DChart w θC φC Φ ψ
    hsol hdata hD hφ p hp
  let R := regionII ce Λ uIn
  have heT : eps ∈ Icc (0:ℝ) ET := ⟨he.1.le,he.2.le.trans (min_le_left _ _)⟩
  have heB : eps ∈ Icc (0:ℝ) EB :=
    ⟨he.1.le,he.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heW : eps ∈ Icc (0:ℝ) EW :=
    ⟨he.1.le,he.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have huT : uIn ∈ Ico (-UT) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1,huIn.2⟩
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg (min_le_right _ _)).trans huIn.1,huIn.2⟩
  obtain ⟨ha,ha1,_,_,_⟩ := HW c hc eps heW
  have ha0 : 0 < ce^2 := lt_of_lt_of_le (by norm_num) ha
  have hce := sq_pos_iff.mp ha0
  have hb : 0 < b := sub_pos.mpr ha1
  have ht : t < 0 := uEps_neg he.1
  have hβ : 0 < β := (Riid288.curveC_exponents ha ha1).2.1
  have hK : 0 < K := (firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha ha1).1
  have hRI : UniqueDiffOn ℝ RI := hsol.2.1
  obtain ⟨hθ,hφC,_,_⟩ := HT c hc eps heT uIn huT Ω r φ hsol hdata
  have hΦ : ContDiffOn ℝ 2 Φ R :=
    Duphia302.phiA_contDiffOn_two hce ha1 hΛ huIn.2 θC φC hθ hφC
  have hneg (q : ℝ × ℝ) (hq : q ∈ D) : q.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he.1 hce q (hDS hq)
  have hDR : D ⊆ R := fun q hq =>
    Eps290.regionIIEps_mem_regionII ht (hDS hq).1 (hneg q hq)
  have hφD := (hφ.mono hDP).differentiableOn one_ne_zero
  have hΦD := hΦ.differentiableOn (by norm_num)
  have hTrace (u : ℝ) (hu : u ∈ Icc uIn t) :
      let v := vCurve ce Λ u
      let V := negativePowerChart b v
      partialU DChart ψ (u,V) = partialU RI φ (u,v)-partialU R Φ (u,v) ∧
      partialV DChart ψ (u,V) =
        2*m*|V|^(2*m-1) * (partialV RI φ (u,v)-partialV R Φ (u,v)) := by
    intro v V
    let q := (u,v)
    obtain ⟨hqD,hqRI⟩ := hCurve u hu
    have hqR := hDR hqD
    have hqP := hDP hqD
    have hφP := hφ.differentiableOn one_ne_zero q hqP
    have hφU := (Model2.partialU_subset hDP hD hqD hφP).trans
      (Model2.partialU_subset hRIP hRI hqRI hφP).symm
    have hφV := (Model2.partialV_subset hDP hD hqD hφP).trans
      (Model2.partialV_subset hRIP hRI hqRI hφP).symm
    have hΦU := Model2.partialU_subset hDR hD hqD (hΦD q hqR)
    have hΦV := Model2.partialV_subset hDR hD hqD (hΦD q hqR)
    have hChart := negativePowerChart_partials hb hneg hD hqD
      ((hφD q hqD).sub ((hΦD q hqR).mono hDR))
    have hU : partialU DChart ψ (u,V) = partialU D (fun q => φ q-Φ q) q := hChart.1
    have hV : partialV DChart ψ (u,V) =
        (b*(-v)^(b-1))⁻¹*partialV D (fun q => φ q-Φ q) q := hChart.2
    have hv : v < 0 := hneg q hqD
    have hJ : (b*(-v)^(b-1))⁻¹ = 2*m*|V|^(2*m-1) := by
      have hvV : |V| = |v|^b := by
        change |-(-v)^b| = _
        rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hv).le _),abs_of_neg hv]
      have hpow : |V|^(2*m-1) = |v|^a := by
        rw [hvV,← Real.rpow_mul (abs_nonneg _)]
        congr 1
        dsimp [m]
        field_simp [hb.ne']
        dsimp [b]
        ring
      rw [hpow,← abs_of_neg hv]
      have H := firstStripPower_reciprocalJacobian (c := c) (eps := eps) (v := v) ha1
      dsimp only at H
      rw [firstStripPower_exponent ha1] at H
      exact H.symm
    rw [hU,hV,DoubleNull.partialU_sub (hD q hqD) (hφD q hqD) ((hΦD q hqR).mono hDR),
      DoubleNull.partialV_sub (hD q hqD) (hφD q hqD) ((hΦD q hqR).mono hDR),hφU,hφV,hΦU,hΦV,hJ]
    exact ⟨rfl,rfl⟩
  have hcurve (x : ℝ) : negativePowerChart b (vCurve ce Λ x) = VC x := by
    have h := firstStripPower_matchingCurve (eps := eps) hΛ hce x
    rw [Eps290.vCurveEps_eq_vCurve] at h
    exact h
  have hp' : p ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t} :=
    firstStripPower_eq_realFirstStrip hΛ hce ha1 ht ▸ image_mono hDS hp
  obtain ⟨s,⟨hs,hVs⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hp'
  change VC s = p.2 at hVs
  have hs0 : s < 0 := hs.2.trans_lt ht
  have hs' : uC p.2 = s := Prio12.strip2B_realFirstStripMatchingTime hK hβ hs0 hVs
  let chartCurve := fun x : ℝ => negativePowerChart b (vCurve ce Λ x)
  have hChartCurve (x : ℝ) : chartCurve x = VC x := hcurve x
  let invPower := negativePowerChart b⁻¹
  let curveTime := fun V => uCurve ce Λ (invPower V)
  let outTrace := fun V => 2*m*|V|^(2*m-1) *
    (partialV RI φ (curveTime V,invPower V)-partialV R Φ (curveTime V,invPower V))
  let inTrace := fun u => partialU RI φ (u,vCurve ce Λ u)-partialU R Φ (u,vCurve ce Λ u)
  have hOutEq (V : ℝ) (hV : V ∈ Icc (VC p.1) p.2) :
      partialV DChart ψ (uC V,V) = outTrace V := by
    have hVmem : (p.1,V) ∈ {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t} :=
      ⟨hp'.1,hp'.2.1,hV.1,hV.2.trans hp'.2.2.2⟩
    obtain ⟨x,⟨hx,hVx⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hVmem
    have hx0 : x < 0 := hx.2.trans_lt ht
    have hx' : uC V = x := Prio12.strip2B_realFirstStripMatchingTime hK hβ hx0 hVx
    have hcx : chartCurve x = V := (hcurve x).trans hVx
    have hv : vCurve ce Λ x < 0 := by
      simpa only [Eps290.vCurveEps_eq_vCurve] using vCurveEps_neg c Λ eps x hΛ hce hx0
    have hInv : invPower V = vCurve ce Λ x := by
      rw [← hcx]
      exact negativePowerChart_inverse hb.ne' hv
    have htime : curveTime V = x := by
      dsimp only [curveTime]
      rw [hInv,Riid288.uCurve_vCurve ha0 hΛ hx0]
    have hh := (hTrace x ⟨hp'.1.trans hx.1,hx.2⟩).2
    change partialV DChart ψ (x,chartCurve x) =
      2*m*|chartCurve x|^(2*m-1) *
        (partialV RI φ (x,vCurve ce Λ x)-partialV R Φ (x,vCurve ce Λ x)) at hh
    rw [hcx] at hh
    simpa only [hx',outTrace,htime,hInv] using hh
  have hInEq (u : ℝ) (hu : u ∈ Icc p.1 s) :
      partialU DChart ψ (u,VC u) = inTrace u := by
    have hh := (hTrace u ⟨hp'.1.trans hu.1,hu.2.trans hs.2⟩).1
    change partialU DChart ψ (u,chartCurve u) = inTrace u at hh
    rwa [hChartCurve] at hh
  have hBound := HB c hc eps heB uIn huB Ω r φ hsol hdata p.1 s hp'.1 hs.1 hs0
  change (∫ V in chartCurve p.1..chartCurve s, outTrace V^2) ≤ _ ∧
    (∫ u in p.1..s, |u|^a*inTrace u^2) ≤ _ at hBound
  rw [hChartCurve,hChartCurve,hVs] at hBound
  refine ⟨?_,?_⟩
  · calc
      _ = ∫ V in VC p.1..p.2, outTrace V^2 := by
        apply intervalIntegral.integral_congr
        intro V hV
        rw [uIcc_of_le hp'.2.2.1] at hV
        change (partialV DChart ψ (uC V,V))^2 = outTrace V^2
        rw [hOutEq V hV]
      _ ≤ _ := hBound.1
  · rw [hs']
    calc
      _ = ∫ u in p.1..s, |u|^a*inTrace u^2 := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hs.1] at hu
        change |u|^a*(partialU DChart ψ (u,VC u))^2 = |u|^a*inTrace u^2
        rw [hInEq u hu]
      _ ≤ _ := hBound.2

end CriticalCollapse.RrChainD
