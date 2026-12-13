module

public import CriticalCollapse.Proofs.Ria279.FifthClauses
public import CriticalCollapse.Proofs.Ria279.ScalarJets
public import CriticalCollapse.Proofs.Ria279.Region
public import CriticalCollapse.Proofs.Ria279.Weights

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node P:main-proposition-region-i#c1-improved-r-weights,
scalar and energy clauses (arXiv v1 L.1213–1222; C2PHI-I L111–275): all
improved scalar radius weights, including both minima, on the frozen
Region I including Gamma. This is a proved intermediate for the parent:
B15's two lapse clauses are not claimed. The landed Rij276 theorem
discharges every scalar jet input; Q,U depend only on c and |Lambda|. -/
theorem mainPropositionRegionI_improvedScalarWeights (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ Q > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    let f := fun q => φ q-garfinklePhi c q
    ∀ p ∈ D,
      energy D f p ≤ Q*(r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 ∧
      |f p| ≤ Q*min ((r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialU D f p| ≤ Q*min ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        (r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) ∧
      |partialV D f p| ≤ Q*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) ∧
      |partialU D (partialV D f) p| ≤ Q*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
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
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  let Q := 1+256*C0^2+T
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQT : T ≤ Q := by dsimp [Q]; nlinarith only [sq_nonneg C0]
  have hQE : 256*C0^2 ≤ Q := by dsimp [Q]; linarith only [hT]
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
  obtain ⟨hφ3,hjets,hjetUV⟩ := regionI_scalarJets hΛ hc hc1 hK huIn.2 hcut hs hdata
  have hRad := riaBc_global_radius_errors hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hGeo := rr63aC1_source_geometry hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre
  have hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G :=
    fun p hp => riaEs_region_triangle (sq_nonneg c) hK hp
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
  have H := c2phiE_of_inputs hΛ hc hc1 hK huIn.2 hC0 hsmall hs hdata
    (Subset.rfl : G ⊆ G) hpast hpR hqR hrrR hφ3 hjets hΩR hjetUV
  let g := fun q => φ q-phi c q
  have he : EqOn f g G := by
    intro p hp
    dsimp only [f,g]
    rw [GarfProv.phi_eq c (hD0 hp)]
  have scale {a w : ℝ} (hw : 0 ≤ w) (ha : a ≤ T*w) : a ≤ Q*w :=
    ha.trans (mul_le_mul_of_nonneg_right hQT hw)
  intro p hp
  have hr := (hdata.1 p hp).1
  have hb := H p hp
  have hbV : |partialV G g p| ≤ T*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := hb.2.2.2.2.2.1
  have hbUV : |partialU G (partialV G g) p| ≤ T*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := hb.2.2.2.2.2.2
  have eU := partialU_congr he hp
  have eV := partialV_congr he hp
  have eUV := partialU_congr (GarfProv.eqOn_partialV he) hp
  rw [improveA1_energy_frozen hD0 hp.2.2.1 (hpast p hp),he hp,eU,eV,eUV]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_right hQE
      (show 0 ≤ (r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 by positivity)
    nlinarith only [hb.2.2.1,hm]
  · exact scale (by positivity) hb.2.2.2.1
  · exact scale (by positivity) hb.2.2.2.2.1
  · have hh := scale (show 0 ≤ (r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) by positivity)
      (show |partialV G g p| ≤ T*((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))) from by
        nlinarith only [hbV])
    nlinarith only [hh]
  · have hh := scale (show 0 ≤ r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) by positivity)
      (show |partialU G (partialV G g) p| ≤ T*(r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))) from by
        nlinarith only [hbUV])
    nlinarith only [hh]

end CriticalCollapse.Ria279
