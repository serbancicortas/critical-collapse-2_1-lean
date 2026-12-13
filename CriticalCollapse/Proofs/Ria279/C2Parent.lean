module

public import CriticalCollapse.Proofs.Ria279.C2MainRoot
public import CriticalCollapse.Proofs.Ria279.ImprovedLapse

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c2-phi-estimates
(arXiv v1 L.1226–1232): all four C2 scalar clauses on frozen Region I,
with the common coefficient and cutoff before uIn and the solution. -/
theorem mainPropositionRegionI_c2_phiEstimates (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    let f := fun q => φ q-garfinklePhi c q
    ∀ p ∈ D,
      |partialV D (scalarForcing D r c) p| ≤ Q*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialU D (partialV D (partialV D (fun q => Real.sqrt (r q)*f q))) p| ≤
        Q*Real.sqrt (r p)*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialV D (partialV D f) p| ≤ Q*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) ∧
      |partialU D (partialV D (partialV D f)) p| ≤ Q*|p.1|^(c^2)*|p.2|^(-c^2-1) := by
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hd : 0 < c^2 := by linarith only [hc]
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let C0 := max 3 (radiusConstant Λ (c^2))
  have hC03 : 3 ≤ C0 := le_max_left _ _
  have hC0 : 1 ≤ C0 := by linarith only [hC03]
  have hC0pos : 0 < C0 := by linarith only [hC03]
  have hRC : radiusConstant Λ (c^2) ≤ C0 := le_max_right _ _
  let CG := 7*C0+8*|Λ| *C0^2
  let A := 4*CG+16*C0
  let B := 4*CG+2*A
  let T := 1+32*C0+4*A+A+B+(4*C0+(3/2)*A)
  let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C0
  let J := (|Λ|/2)*(C0*(1+L)+3*C0/4)
  let CF := (2*C0+(|Λ|/2)*C0)+(2*C0+4*J)+4*C0
  let CN := CF+3*T+((|Λ|/2)*C0)*T+(4*J)*T
  let CW := CN/2+4*T+2*((|Λ|/2)*C0)*T+12*J*T
  let Q := 1+CF+CW+5*CN
  have hC00 : 0 ≤ C0 := hC0pos.le
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  have hCW : 0 ≤ CW := by dsimp [CW]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨US,hUS,hSmall⟩ := improveA1_radius_cutoff C0 K (c^2) hC0pos.le hK (sq_nonneg c) hc1
  let U := min (bootstrapThreshold Λ (c^2) K) US
  have hU : 0 < U := lt_min (riaBc_threshold_positive hΛ hc hc1 hK) hUS
  refine ⟨Q,hQ,U,hU,?_⟩
  intro uIn huIn D Ω r φ hs hdata f
  have heD : D = regionK (c^2) K uIn := regionI_eq_regionK hd
  rw [heD] at hs hdata ⊢
  let G := regionK (c^2) K uIn
  have hD0 : G ⊆ D0 := regionK_subset_D0 hK
  have huabs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := huabs.trans (min_le_left _ _)
  have hsmall : C0*epsilonK (c^2) K uIn ≤ 1/64 := hSmall uIn
    ⟨by have hh := min_le_right (bootstrapThreshold Λ (c^2) K) US; linarith only [huIn.1,hh],huIn.2⟩
  have hpos : ∀ p ∈ G, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    exact lt_of_le_of_ne (hdata.1 p hp).1 (fun he => hlt.ne ((hdata.1 p hp).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ G → r (t,t) = 0 ∧ partialV G r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  obtain ⟨hφ3,_hjets,_hjetUV⟩ := regionI_scalarJets hΛ hc hc1 hK huIn.2 hcut hs hdata
  have hRad := riaBc_global_radius_errors hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hGeo := rr63aC1_source_geometry hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hpR : ∀ p ∈ G, |partialV G r p-1/2| ≤ C0*(r p)^2*(|p.1|/|p.2|)^(c^2) := by
    intro p hp
    have hh := (hRad p hp).2.2.2.2.2.2.1
    have hm := mul_le_mul_of_nonneg_right hRC (show 0 ≤ (r p)^2*(|p.1|/|p.2|)^(c^2) by positivity)
    nlinarith only [hh,hm]
  have hqR : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C0*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) := by
    intro p hp
    have hr := (hdata.1 p hp).1
    exact ((hRad p hp).2.2.2.2.2.2.2.1).trans (mul_le_mul_of_nonneg_right hRC (by positivity))
  have hrrR : ∀ p ∈ G, |r p-radius p| ≤
      C0*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) := by
    intro p hp
    have hr := (hdata.1 p hp).1
    exact ((hRad p hp).2.2.2.2.2.2.2.2).trans (mul_le_mul_of_nonneg_right hRC (by positivity))
  have hΩR : ∀ p ∈ G, Ω p ≤ C0*(|p.1|/|p.2|)^(c^2) := by
    intro p hp
    exact ((hGeo p hp).2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_right hC03 (Real.rpow_nonneg (by positivity) _))
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn.2 hcut
  have hΓ : ∀ t, (t,t) ∈ G → r (t,t) = 0 ∧ partialV G r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV G Ω (t,t) = 0 ∧ φ (t,t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.2.2.2.2.2,hh.2.1⟩
  have H := c2phiMain_source hΛ hc hc1 hK hC0 huIn.2 hsmall hP1 hs hΓ hpR hqR hrrR hφ3 hΩR
  let f0 := fun q => φ q-phi c q
  have heF : EqOn f f0 G := by
    intro p hp
    dsimp only [f,f0]
    rw [GarfProv.phi_eq c (hD0 hp)]
  have heV : EqOn (partialV G f) (partialV G f0) G := fun p hp => partialV_congr heF hp
  have heVV : EqOn (partialV G (partialV G f)) (partialV G (partialV G f0)) G := fun p hp => partialV_congr heV hp
  have heW : EqOn (fun q => Real.sqrt (r q)*f q) (fun q => Real.sqrt (r q)*f0 q) G :=
    fun p hp => congrArg (fun x => Real.sqrt (r p)*x) (heF hp)
  have heWV : EqOn (partialV G (fun q => Real.sqrt (r q)*f q))
      (partialV G (fun q => Real.sqrt (r q)*f0 q)) G := fun p hp => partialV_congr heW hp
  have heWVV : EqOn (partialV G (partialV G (fun q => Real.sqrt (r q)*f q)))
      (partialV G (partialV G (fun q => Real.sqrt (r q)*f0 q))) G := fun p hp => partialV_congr heWV hp
  intro p hp
  rw [partialU_congr heWVV hp,heVV hp,partialU_congr heVV hp]
  exact H p hp

end CriticalCollapse.Ria279
