module

public import CriticalCollapse.Proofs.Ria279.Region
public import CriticalCollapse.Proofs.Ria279.Weights
public import CriticalCollapse.Proofs.Ria279.RadiusMixed
public import CriticalCollapse.Proofs.Rij276.CentreValues

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c1-lapse-and-r-estimates
(arXiv v1 L.1201–1209): both first log-lapse error bounds, the actual outgoing
lapse derivative, both mixed third radius derivatives, and both second
pure radius derivatives. These estimates include Gamma and use the frozen
background, with all constants fixed before the initial time and solution. -/
theorem mainPropositionRegionI_c1_lapseAndREstimates (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ C > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    let δ := 1+alphaC c/(2*c^2)-alphaC c
    let L := fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q)
    ∀ p ∈ D,
      |partialV D L p| ≤ C*|p.1|^(δ+1/2)*|p.2|^(-(1:ℝ)/2) ∧
      |partialU D L p| ≤ C*|p.1|^δ ∧
      |partialV D Ω p| ≤ C*|p.1|^(c^2)*|p.2|^(-(c^2)-1) ∧
      |partialU D (partialV D (partialV D r)) p| ≤ C*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialU D (partialU D (partialV D r)) p| ≤ C*(|p.1|/|p.2|)^(c^2) ∧
      |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialU D (partialU D r) p| ≤ C*|p.1| := by
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hd : 0 < c^2 := by linarith only [hc]
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let Lv := lapseVConstant Λ (c^2) K
  let Lu := lapseUConstant Λ (c^2) K
  obtain ⟨_,_,_,_,_,hLv,hLu⟩ := rr63aC1_constants_nonneg (Λ := Λ) hc hc1 hK
  let A := 6*|Λ| *(2+Lv)
  let B := (3/2)*|Λ| *(2+Lu)/(1-c^2)
  let Dv := 3*(1+Lv)
  have hA : 0 ≤ A := by dsimp [A,Lv]; positivity
  have hB : 0 ≤ B := by dsimp [B,Lu]; positivity
  have hDv : 0 ≤ Dv := by dsimp [Dv,Lv]; positivity
  let C := 1+Lv+Lu+Dv+A+B
  have hC : 0 < C := by dsimp only [C,Lv,Lu]; nlinarith only [hLv,hLu,hA,hB,hDv]
  have hCLv : Lv ≤ C := by dsimp only [C,Lv,Lu]; nlinarith only [hLv,hLu,hA,hB,hDv]
  have hCLu : Lu ≤ C := by dsimp only [C,Lv,Lu]; nlinarith only [hLv,hLu,hA,hB,hDv]
  have hCDv : Dv ≤ C := by dsimp only [C,Lv,Lu]; nlinarith only [hLv,hLu,hA,hB,hDv]
  have hCA : A ≤ C := by dsimp only [C,Lv,Lu]; nlinarith only [hLv,hLu,hA,hB,hDv]
  have hCB : B ≤ C := by dsimp only [C,Lv,Lu]; nlinarith only [hLv,hLu,hA,hB,hDv]
  have hCvMix : (3/2)*|Λ| *(2+Lv) ≤ C := by
    have hn : 0 ≤ |Λ| *(2+Lv) := by dsimp [Lv]; positivity
    dsimp only [A] at hCA
    nlinarith only [hCA,hn]
  have hCuMix : (3/2)*|Λ| *(2+Lu) ≤ C := by
    have hn : 0 ≤ (3/2)*|Λ| *(2+Lu) := by dsimp [Lu]; positivity
    have hden : 0 < 1-c^2 := by linarith only [hc1]
    have hh : (3/2)*|Λ| *(2+Lu) ≤ B := by
      dsimp only [B]
      apply (le_div_iff₀ hden).2
      nlinarith only [hn,mul_nonneg hn (sq_nonneg c)]
    exact hh.trans hCB
  let U := bootstrapThreshold Λ (c^2) K
  refine ⟨C,hC,U,riaBc_threshold_positive hΛ hc hc1 hK,?_⟩
  intro uIn huIn D Ω r φ hs hdata δ L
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
  have hLapse := rr63aC1_lapseFirst hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hCrude := rr63aC1_crudeLapse hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hRadius := rr63aC1_radiusFirst hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hMixed := regionI_mixedRadius hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hδ : δ = (1-c^2)*(3+2*c^2)/2 := (improveA1_exponent hc hc1).1
  have heL : EqOn L (logLapseError Ω c) G := by
    intro p hp
    dsimp only [L,logLapseError]
    rw [GarfProv.lapse_eq c (hD0 hp)]
  intro p hp
  have hu : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hv : 0 < |p.2| := abs_pos.mpr (hD0 hp).2.ne
  have hr0 := (hdata.1 p hp).1
  have hX (e : ℝ) : 0 ≤ (|p.1|/|p.2|)^e := by positivity
  have hM := hMixed p hp
  have hvMix := mul_le_mul_of_nonneg_right hCvMix (hX (c^2+1))
  have huMix := mul_le_mul_of_nonneg_right hCuMix (hX (c^2))
  have hMixedV : |partialU G (partialV G (partialV G r)) p| ≤ C*(|p.1|/|p.2|)^(c^2+1) :=
    hM.1.trans (by nlinarith only [hvMix])
  have hMixedU : |partialU G (partialU G (partialV G r)) p| ≤ C*(|p.1|/|p.2|)^(c^2) :=
    hM.2.trans (by nlinarith only [huMix])
  by_cases hdg : p.1 = p.2
  · have ep : p = (p.1,p.1) := Prod.ext rfl hdg.symm
    have ht : p.1 ∈ Ico uIn 0 := ⟨hp.1,hp.2.1⟩
    obtain ⟨_,_,_,_,_,_,hlu,hlv,_,hdv,hruu,hrvv⟩ :=
      rr63aC1_centreValues hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre p.1 ht
    have zLu : partialU G L p = 0 := (partialU_congr heL hp).trans
      ((congrArg (partialU G (logLapseError Ω c)) ep).trans hlu)
    have zLv : partialV G L p = 0 := (partialV_congr heL hp).trans
      ((congrArg (partialV G (logLapseError Ω c)) ep).trans hlv)
    have zDv : partialV G Ω p = 0 := (congrArg (partialV G Ω) ep).trans hdv
    have zRuu : partialU G (partialU G r) p = 0 :=
      (congrArg (partialU G (partialU G r)) ep).trans hruu
    have zRvv : partialV G (partialV G r) p = 0 :=
      (congrArg (partialV G (partialV G r)) ep).trans hrvv
    dsimp only [G] at zLu zLv zDv zRuu zRvv
    refine ⟨?_,?_,?_,hMixedV,hMixedU,?_,?_⟩
    all_goals simp only [zLu,zLv,zDv,zRuu,zRvv,abs_zero]
    all_goals positivity
  have hlt : p.1 < p.2 := lt_of_le_of_ne hp.2.2.1 hdg
  have hL := hLapse p hp hlt
  change |partialV G (logLapseError Ω c) p| ≤ Lv*|p.1|^((1-c^2)*(3+2*c^2)/2)*Real.sqrt (|p.1|/|p.2|) ∧
    |partialU G (logLapseError Ω c) p| ≤ Lu*|p.1|^((1-c^2)*(3+2*c^2)/2) at hL
  rw [← hδ] at hL
  have hcr := hCrude p hp hlt
  have hrad := hRadius p hp hlt
  change |partialV G (partialV G r) p| ≤ A*r p*(|p.1|/|p.2|)^(c^2+1) ∧
    |partialU G (partialU G r) p| ≤ B*|p.1| at hrad
  have hPower : |p.1|^δ*Real.sqrt (|p.1|/|p.2|) = |p.1|^(δ+1/2)*|p.2|^(-(1:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,Real.div_rpow hu.le hv.le,
      div_eq_mul_inv (|p.1|^((1:ℝ)/2)) (|p.2|^((1:ℝ)/2)),← Real.rpow_neg hv.le]
    rw [← mul_assoc,← Real.rpow_add hu]
    norm_num
  have hPowerΩ : (|p.1|/|p.2|)^(c^2)/|p.2| = |p.1|^(c^2)*|p.2|^(-(c^2)-1) := by
    rw [Real.div_rpow hu.le hv.le,div_eq_mul_inv (|p.1|^(c^2)) (|p.2|^(c^2)),
      ← Real.rpow_neg hv.le,div_eq_mul_inv _ |p.2|,← Real.rpow_neg_one |p.2|,
      mul_assoc,← Real.rpow_add hv]
    simp only [sub_eq_add_neg]
  have hVL := mul_le_mul_of_nonneg_right hCLv (show 0 ≤ |p.1|^δ*Real.sqrt (|p.1|/|p.2|) by positivity)
  have hUL := mul_le_mul_of_nonneg_right hCLu (Real.rpow_nonneg hu.le δ)
  have hDO := mul_le_mul_of_nonneg_right hCDv (show 0 ≤ (|p.1|/|p.2|)^(c^2)/|p.2| by positivity)
  have hRV := mul_le_mul_of_nonneg_right hCA (show 0 ≤ r p*(|p.1|/|p.2|)^(c^2+1) by positivity)
  have hRU := mul_le_mul_of_nonneg_right hCB (abs_nonneg p.1)
  refine ⟨?_,?_,?_,hMixedV,hMixedU,?_,?_⟩
  · rw [partialV_congr heL hp]
    have hh : |partialV G (logLapseError Ω c) p| ≤ C*(|p.1|^δ*Real.sqrt (|p.1|/|p.2|)) := by
      nlinarith only [hL.1,hVL]
    rw [hPower] at hh
    nlinarith only [hh]
  · rw [partialU_congr heL hp]
    nlinarith only [hL.2,hUL]
  · change |partialV G Ω p| ≤ _
    have hcrV : |partialV G Ω p| ≤ Dv*((|p.1|/|p.2|)^(c^2)/|p.2|) := by
      convert hcr.1 using 1
      ring
    have hh := hcrV.trans hDO
    rw [hPowerΩ] at hh
    nlinarith only [hh]
  · nlinarith only [hrad.1,hRV]
  · nlinarith only [hrad.2,hRU]

end CriticalCollapse.Ria279
