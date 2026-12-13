module

public import CriticalCollapse.Proofs.Ria279.Region
public import CriticalCollapse.Proofs.Ria279.Weights
public import CriticalCollapse.Proofs.Ria279.WeightedCentre
public import CriticalCollapse.Proofs.Rij276.ScalarFirst
public import CriticalCollapse.Proofs.Rij276.Constants
public import CriticalCollapse.Proofs.Rij276.CentreValues

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c1-phi-estimates
(arXiv v1 L.1183–1200): the C0 bound, forcing bound, weighted wave identity,
and both C1 scalar bounds on the frozen Region I. The identity and all pointwise estimates include Gamma; the mixed
weighted derivative is proved to vanish there using source factorization. C,U depend only on c,|Lambda|.
The source chain is the landed RR-63A-C1 development at this fixed c,K. -/
theorem mainPropositionRegionI_c1_phiEstimates (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ C > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    let f := fun q => φ q-garfinklePhi c q
    let δ := 1+alphaC c/(2*c^2)-alphaC c
    ∀ p ∈ D,
      |f p| ≤ C*r p*|p.1|^δ ∧
      |scalarForcing D r c p| ≤ C*r p*(|p.1|/|p.2|)^(c^2) ∧
      (partialU D (partialV D (fun q => Real.sqrt (r q)*f q)) p =
          scalarForcing D r c p/(2*Real.sqrt (r p))+
          (Λ/4)*f p*Real.sqrt (r p)*Ω p-
          f p*partialU D r p*partialV D r p/(4*r p*Real.sqrt (r p))) ∧
      |partialU D f p| ≤ C*|p.1|^δ ∧
      |partialV D f p| ≤ C*(|p.1|^(c^2+1)*|p.2|^(-(c^2))+|p.1|^δ) := by
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hd : 0 < c^2 := by linarith only [hc]
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let C0 := radiusConstant Λ (c^2)
  let E := energyConstant Λ (c^2) K
  let Cu := scalarUConstant Λ (c^2) K
  let Cv := scalarVConstant Λ (c^2) K
  have hC0 : 0 ≤ C0 := by dsimp [C0,radiusConstant]; positivity
  have hE : 0 ≤ E := (riaBc_constants_positive (Λ := Λ) (d := c^2) hK).2.1.le
  obtain ⟨_,hCu,hCv,_,_,_,_⟩ := rr63aC1_constants_nonneg (Λ := Λ) hc hc1 hK
  let C := 1+2*Real.sqrt E+4*C0+Cu+Cv
  have hC : 0 < C := by dsimp [C,Cu,Cv] at *; positivity
  have hCC0 : 4*C0 ≤ C := by dsimp only [C,Cu,Cv]; nlinarith only [Real.sqrt_nonneg E,hCu,hCv]
  have hCE : 2*Real.sqrt E ≤ C := by dsimp only [C,Cu,Cv]; nlinarith only [hC0,hCu,hCv]
  have hCCu : Cu ≤ C := by dsimp only [C,Cu,Cv]; nlinarith only [hC0,Real.sqrt_nonneg E,hCv]
  have hCCv : Cv ≤ C := by dsimp only [C,Cu,Cv]; nlinarith only [hC0,Real.sqrt_nonneg E,hCu]
  let U := bootstrapThreshold Λ (c^2) K
  refine ⟨C,hC,U,riaBc_threshold_positive hΛ hc hc1 hK,?_⟩
  intro uIn huIn D Ω r φ hs hdata f δ
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK hd
  rw [heD] at hs hdata ⊢
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  let G := regionK (c^2) K uIn
  have hD0 : G ⊆ D0 := regionK_subset_D0 hK
  have hpos : ∀ p ∈ G, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    have hh := hdata.1 p hp
    exact lt_of_le_of_ne hh.1 (fun he => hlt.ne (hh.2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ G → r (t,t) = 0 ∧ partialV G r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  have h0 := rr63aC1_c0 hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hF := rr63aC1_forcing hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hPhi := rr63aC1_scalarFirst hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  let g := fun q => φ q-phi c q
  have he : EqOn f g G := by
    intro q hq
    dsimp only [f,g]
    rw [GarfProv.phi_eq c (hD0 hq)]
  have hw : EqOn (fun q => Real.sqrt (r q)*f q) (weightedScalar r φ c) G := by
    intro q hq
    change Real.sqrt (r q)*f q = Real.sqrt (r q)*g q
    rw [he hq]
  have hwV := GarfProv.eqOn_partialV hw
  have hδ : δ = (1-c^2)*(3+2*c^2)/2 := (improveA1_exponent hc hc1).1
  intro p hp
  have hr0 := (hdata.1 p hp).1
  have hu : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hv : 0 < |p.2| := abs_pos.mpr (hD0 hp).2.ne
  have hp0 := hD0 hp
  have he0 := he hp
  have heU := partialU_congr he hp
  have heV := partialV_congr he hp
  have hh0 := (h0 p hp).2
  change |g p| ≤ 2*Real.sqrt E*r p*|p.1|^((1-c^2)*(3+2*c^2)/2) at hh0
  rw [← he0,← hδ] at hh0
  have hm0 := mul_le_mul_of_nonneg_right hCE (show 0 ≤ r p*|p.1|^δ by positivity)
  have hpu := (hPhi p hp).1
  have hpv := (hPhi p hp).2
  change |partialU G g p| ≤ Cu*|p.1|^((1-c^2)*(3+2*c^2)/2) at hpu
  change |partialV G g p| ≤ 2*C0*|p.1| *(|p.1|/|p.2|)^(c^2)+Cv*|p.1|^((1-c^2)*(3+2*c^2)/2) at hpv
  rw [← hδ] at hpu hpv
  have hpow : |p.1| *(|p.1|/|p.2|)^(c^2) = |p.1|^(c^2+1)*|p.2|^(-(c^2)) := by
    rw [Real.div_rpow hu.le hv.le,div_eq_mul_inv (|p.1|^(c^2)) (|p.2|^(c^2)),
      ← Real.rpow_neg hv.le,Real.rpow_add hu,Real.rpow_one]
    ring
  refine ⟨by nlinarith only [hh0,hm0],?_,?_,?_,?_⟩
  · by_cases hdg : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl hdg.symm
      have ht : p.1 ∈ Ico uIn 0 := ⟨hp.1,hp.2.1⟩
      have hcen := rr63aC1_centreValues hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre p.1 ht
      have hz : scalarForcing G r c p = 0 := by rw [ep]; exact hcen.2.1
      rw [hz,abs_zero]
      positivity
    · have hh := hF p hp (lt_of_le_of_ne hp.2.2.1 hdg)
      have hm := mul_le_mul_of_nonneg_right hCC0 (show 0 ≤ r p*(|p.1|/|p.2|)^(c^2) by positivity)
      nlinarith only [hh,hm]
  · rw [partialU_congr hwV hp,he0]
    by_cases hdg : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl hdg.symm
      have ht : p.1 ∈ Ico uIn 0 := ⟨hp.1,hp.2.1⟩
      have hcen := rr63aC1_centreValues hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre p.1 ht
      have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn.2 hcut
      obtain ⟨a,b,hab,hpT,hT⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn.2 hP1 p hp
      have hz : ∀ s ∈ Icc a b, r (s,s) = 0 ∧ partialV G r (s,s) = 1/2 ∧
          g (s,s) = 0 ∧ partialV G g (s,s) = 0 := by
        intro s hsI
        have hsG : (s,s) ∈ G := hT ⟨hsI.1,le_rfl,hsI.2⟩
        have hs0 : s ∈ Ico uIn 0 := ⟨hsG.1,hsG.2.1⟩
        have hcs := rr63aC1_centreValues hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre s hs0
        exact ⟨(hcentre s hsG).1,(hcentre s hsG).2.1,hcs.1,hcs.2.2.2.2.2.1⟩
      have hg2 : ContDiffOn ℝ 2 g G := hs.2.2.2.2.1.sub
        (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
      have hzMix := weightedCentre_mixed_zero hab hs.2.1
        (hs.2.2.2.1.of_le (by norm_num)) hg2 hT hz
        (fun q hq hlt => hpos q (hT hq) hlt) (t := p.1)
        (show p.1 ∈ Icc a b from ⟨hpT.1,by rw [hdg]; exact hpT.2.2⟩)
      have hF0 : scalarForcing G r c p = 0 := by rw [ep]; exact hcen.2.1
      have hg0 : g p = 0 := by rw [ep]; exact hcen.1
      have hm0 : partialU G (partialV G (weightedScalar r φ c)) p = 0 := by
        rw [ep]
        exact hzMix
      change partialU G (partialV G (weightedScalar r φ c)) p = _
      rw [hm0,hF0,hg0]
      simp only [zero_div,zero_mul,mul_zero,sub_zero,zero_add]
    · exact rr63aC1_weightedWave (c := c) hs hD0 hp (lt_of_le_of_ne hp.2.2.1 hdg)
        (hpos p hp (lt_of_le_of_ne hp.2.2.1 hdg))
  · rw [heU]
    exact hpu.trans (mul_le_mul_of_nonneg_right hCCu (Real.rpow_nonneg hu.le δ))
  · rw [heV]
    rw [mul_assoc (2*C0) |p.1| ((|p.1|/|p.2|)^(c^2)),hpow] at hpv
    have hTwo : 2*C0 ≤ C := by linarith only [hCC0,hC0]
    have hm₁ := mul_le_mul_of_nonneg_right hTwo
      (show 0 ≤ |p.1|^(c^2+1)*|p.2|^(-(c^2)) by positivity)
    have hm₂ := mul_le_mul_of_nonneg_right hCCv (Real.rpow_nonneg hu.le δ)
    nlinarith only [hpv,hm₁,hm₂]

end CriticalCollapse.Ria279
