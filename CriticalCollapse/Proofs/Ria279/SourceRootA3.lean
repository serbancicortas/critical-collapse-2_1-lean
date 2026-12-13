module

public import CriticalCollapse.Proofs.Ria279.Integrals
public import CriticalCollapse.Proofs.Ria279.Bridge
public import CriticalCollapse.Proofs.LocRi191.A3Root

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1156–1166;; RI-GAPS-A L93–96; fix): all
five displayed error-integral bounds and the factor-one-half A1 improvement.
The common radius coefficient is quantified before C and U. These constants
may depend on C_A3, which the A3 predecessor chooses before the initial time,
triangle and fields. Only A1 and the three improved radius estimates are
assumed, with the frozen scalar error and within-domain derivatives. -/
theorem mainPropositionRegionI_improveA1_errorBounds_A3 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (C_A3 : ℝ) (hC_A3 : 1 ≤ C_A3) :
    ∃ C > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ lo hi : ℝ,
    uIn ≤ lo → lo < hi → hi < 0 →
    let G := RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi
    let δ := 1+alphaC c/(2*c^2)-alphaC c
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ G Ω r φ → HasCenterData G (phiCenterLog c) Ω r φ →
    (∀ p ∈ G, energy G (fun q => φ q-garfinklePhi c q) p ≤ r p*|p.1|^δ) →
    (∀ p ∈ G, |partialV G r p-1/2| ≤ C_A3*(r p)^2*(|p.1|/|p.2|)^(c^2)) →
    (∀ p ∈ G, |partialU G r p+1/2| ≤
      C_A3*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|)) →
    (∀ p ∈ G, |r p-garfinkleR p| ≤
      C_A3*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) →
    let f := fun q => φ q-garfinklePhi c q
    ∀ p ∈ G,
      (∫ s in p.1..p.2, ∫ t in s..p.2, |riaErrorI G r f (s,t)|) ≤
        C*(r p)^3*|p.1|^δ*(|p.1|/|p.2|)^(c^2) ∧
      (∫ s in p.1..p.2, ∫ t in s..p.2, |riaErrorI G r f (s,t)|) ≤
        C*r p*|p.1|^(δ+2-alphaC c) ∧
      (∫ s in p.1..p.2, ∫ t in s..p.2, incomingII G r f c (s,t)) ≤
        C*(r p)^2*|p.1|^(δ/2)*(|p.1|/|p.2|)^(c^2-1/2) ∧
      (∫ s in p.1..p.2, ∫ t in s..p.2, outgoingII1 G r f c (s,t)) ≤
        C*(r p)^2*|p.1|^(δ/2)*(|p.1|/|p.2|)^(c^2-1/2) ∧
      (∫ s in p.1..p.2, ∫ t in s..p.2, outgoingII2 G r f c (s,t)) ≤
        C*r p*|p.1|^(1+δ/2)*Real.sqrt (|Real.log (|p.1|)|) ∧
      energy G f p ≤ (1/2)*(r p*|p.1|^δ) := by
  let δ := 1+alphaC c/(2*c^2)-alphaC c
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hδ := (improveA1_exponent hc hc1).2.1
  have hδeq : δ = (1-c^2)*(3+2*c^2)/2 := (improveA1_exponent hc hc1).1
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let C₀ := C_A3
  have hC₀ : 1 ≤ C₀ := hC_A3
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  let L := Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(7*Real.exp 1))
  let CE := 4*C₀^2*(20*K^(1/2-c^2)+8*L)^2
  obtain ⟨US,hUS,hSmall⟩ := improveA1_radius_cutoff C₀ K (c^2) hC₀pos.le hK (sq_nonneg c) hc1
  obtain ⟨UE,hUE,hEnergyCut⟩ := improveA3_bootstrap_power CE δ (by dsimp [CE]; positivity) hδ
  let C := 64*C₀*(1+K^(-(c^2))+Real.sqrt (|Real.log K|+2))
  have hCK : 0 ≤ C₀*K^(-(c^2)) := by positivity
  have hCL : 0 ≤ C₀*Real.sqrt (|Real.log K|+2) := by positivity
  have hC : 0 < C := by dsimp [C]; nlinarith only [hC₀pos,hCK,hCL]
  have hC16 : 16*C₀ ≤ C := by dsimp [C]; nlinarith only [hC₀pos,hCK,hCL]
  have hCK16 : 16*C₀*K^(-(c^2)) ≤ C := by dsimp [C]; nlinarith only [hC₀pos,hCK,hCL]
  have hC32 : 32*C₀ ≤ C := by dsimp [C]; nlinarith only [hC₀pos,hCK,hCL]
  have hCL8 : 8*C₀*Real.sqrt (|Real.log K|+2) ≤ C := by dsimp [C]; nlinarith only [hC₀pos,hCK,hCL]
  let U := min US (min UE (min 1 (Real.exp (-1))))
  have hU : 0 < U := lt_min hUS (lt_min hUE (lt_min (by norm_num) (Real.exp_pos _)))
  have hUUS : U ≤ US := min_le_left _ _
  have hUUE : U ≤ UE := (min_le_right _ _).trans (min_le_left _ _)
  have hU1 : U ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUexp : U ≤ Real.exp (-1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C,hC,U,hU,?_⟩
  intro uIn huIn lo hi huLo hlo hhi G δ' Ω r φ hs hdata hA1 hpR hqR hrrR' f
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith only [huIn.1,hUUS],huIn.2⟩
  have huabs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have hD0 : G ⊆ D0 := fun p hp => ⟨hp.1.2.2.1,hp.2.2.2.2.trans_lt hhi⟩
  have hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G := fun p hp =>
    improveA3_bootstrap_triangle (by linarith only [hc]) hΛ.ne hp
  have hregion : G ⊆ regionK (c^2) K uIn := by
    intro p hp
    refine ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,?_⟩
    have he : 1+alphaC c/c^2 = c^2+2 := by
      rw [alphaC,mul_div_cancel_left₀ _ (show 0 < c^2 by linarith only [hc]).ne']
      ring
    simpa only [regionI,he] using hp.1.2.2.2
  have hrrR : ∀ p ∈ G, |r p-radius p| ≤ C₀*
      min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) := hrrR'
  let g := fun q => φ q-phi c q
  have he : EqOn f g G := by
    intro p hp
    dsimp only [f,g]
    rw [GarfProv.phi_eq c (hD0 hp)]
  have heE : ∀ p ∈ G, energy G f p = energy G g p :=
    fun p hp => improveA1_energy_frozen hD0 hp.1.2.2.1 (hpast p hp)
  have hA1g : ∀ p ∈ G, energy G g p ≤ r p*|p.1|^δ := by
    intro p hp
    rw [← heE p hp]
    exact hA1 p hp
  have hsmall := hSmall uIn huS
  have hEnergy := riaEs C₀ hΛ hc hc1 hK huIn.2 (huabs.trans hU1) hC₀ hs hdata
    hregion hpast hsmall hpR hqR hrrR
  intro p hp
  have hpU : |p.1| ≤ U := by rw [abs_of_neg hp.1.2.1]; linarith only [huIn.1,hp.1.1]
  have hEnergy' : energy G f p ≤ (1/2)*(r p*|p.1|^δ) := by
    rw [heE p hp]
    have hE : energy G g p ≤ CE*(r p*|p.1|^(2*δ)) := by
      simpa only [CE,L,hδeq] using hEnergy p hp
    have hcut := hEnergyCut |p.1| ⟨abs_nonneg _,hpU.trans hUUE⟩
    have hm := mul_le_mul_of_nonneg_left hcut (hdata.1 p hp).1
    nlinarith only [hE,hm]
  by_cases hediag : p.1 = p.2
  · have hr0 : r p = 0 := (hdata.1 p hp).2.mpr hediag
    simp [energy,hediag,hr0]
  have hlt : p.1 < p.2 := lt_of_le_of_ne hp.1.2.2.1 hediag
  have hT := hpast p hp
  have hInts := improveA1_errorIntegrals hΛ hc hc1 hK huIn.2 hC₀ hδ.le hsmall hs hdata
    hregion hpast hpR hqR hrrR hA1g hlt hp (hpU.trans hUexp)
  have eI := improveA1_triangle_congr hlt.le
    (fun q hq => congrArg abs (improveA1_errors_congr (c := c) (r := r) he (hT hq)).1)
  have eIn := improveA1_triangle_congr hlt.le
    (fun q hq => (improveA1_errors_congr (c := c) (r := r) he (hT hq)).2.1)
  have eO1 := improveA1_triangle_congr hlt.le
    (fun q hq => (improveA1_errors_congr (c := c) (r := r) he (hT hq)).2.2.1)
  have eO2 := improveA1_triangle_congr hlt.le
    (fun q hq => (improveA1_errors_congr (c := c) (r := r) he (hT hq)).2.2.2)
  have hr0 := (hdata.1 p hp).1
  have hmI := mul_le_mul_of_nonneg_right hC16
    (show 0 ≤ (r p)^3*|p.1|^δ*(|p.1|/|p.2|)^(c^2) by positivity)
  have hmIK := mul_le_mul_of_nonneg_left hInts.2.1 (show 0 ≤ 16*C₀ by positivity)
  have hmIFinal := mul_le_mul_of_nonneg_right hCK16
    (show 0 ≤ r p*|p.1|^(δ+2-alphaC c) by positivity)
  have hmIn := mul_le_mul_of_nonneg_right hC32
    (show 0 ≤ (r p)^2*|p.1|^(δ/2)*(|p.1|/|p.2|)^(c^2-1/2) by positivity)
  have hmOut := mul_le_mul_of_nonneg_right hC16
    (show 0 ≤ (r p)^2*|p.1|^(δ/2)*(|p.1|/|p.2|)^(c^2-1/2) by positivity)
  have hmLog := mul_le_mul_of_nonneg_right hCL8
    (show 0 ≤ r p*|p.1|^(1+δ/2)*Real.sqrt (|Real.log (|p.1|)|) by positivity)
  dsimp only [g] at hInts
  simp only [Prod.mk.eta] at hInts
  dsimp only [δ,δ'] at hmI hmIK hmIFinal hmIn hmOut hmLog ⊢
  refine ⟨?_,?_,?_,?_,?_,hEnergy'⟩
  · rw [eI]
    nlinarith only [hInts.1,hmI]
  · rw [eI]
    nlinarith only [hInts.1,hmIK,hmIFinal]
  · rw [eIn]
    nlinarith only [hInts.2.2.1,hmIn]
  · rw [eO1]
    nlinarith only [hInts.2.2.2.1,hmOut]
  · rw [eO2]
    nlinarith only [hInts.2.2.2.2,hmLog]

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1156–1166), composed with the landed improve-A3-dvr export
(arXiv v1 L.1122–1132; fix). The A3 coefficient CR is enlarged to
C_A3 = max 1 CR, uniformly before the fields, and supplies all three radius
premises of the generalized A1 theorem. The conclusion records those premises
and all five integral bounds and the factor-one-half energy improvement.
The gamma/radius comparisons and A3 assumption are exactly the A3 export's
inputs; no A2 bootstrap assumption is added. -/
theorem mainPropositionRegionI_improveA1_errorBounds_A3_compose
    (c Λ : ℝ) (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ C_A3 ≥ 1, ∃ C > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ lo hi : ℝ,
    uIn ≤ lo → lo < hi → hi < 0 →
    let G := RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi
    let δ := 1+alphaC c/(2*c^2)-alphaC c
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ G Ω r φ → HasCenterData G (phiCenterLog c) Ω r φ →
    (∀ p ∈ G, energy G (fun q => φ q-garfinklePhi c q) p ≤ r p*|p.1|^δ) →
    (∀ p ∈ G, |Ω p/partialV G r p| ≤ 4*|garfinkleGamma c p|) →
    (∀ p ∈ G, r p ≤ 4*(|p.1|-|p.2|)) →
    (∀ p ∈ G, |partialV G r p-1/2| ≤ |p.1|^((2-alphaC c)/2)) →
    (∀ p ∈ G,
      |partialV G r p-1/2| ≤ C_A3*(r p)^2*(|p.1|/|p.2|)^(c^2) ∧
      |partialU G r p+1/2| ≤
        C_A3*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
      |r p-garfinkleR p| ≤
        C_A3*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) ∧
    let f := fun q => φ q-garfinklePhi c q
    ∀ p ∈ G,
      (∫ s in p.1..p.2, ∫ t in s..p.2, |riaErrorI G r f (s,t)|) ≤
        C*(r p)^3*|p.1|^δ*(|p.1|/|p.2|)^(c^2) ∧
      (∫ s in p.1..p.2, ∫ t in s..p.2, |riaErrorI G r f (s,t)|) ≤
        C*r p*|p.1|^(δ+2-alphaC c) ∧
      (∫ s in p.1..p.2, ∫ t in s..p.2, incomingII G r f c (s,t)) ≤
        C*(r p)^2*|p.1|^(δ/2)*(|p.1|/|p.2|)^(c^2-1/2) ∧
      (∫ s in p.1..p.2, ∫ t in s..p.2, outgoingII1 G r f c (s,t)) ≤
        C*(r p)^2*|p.1|^(δ/2)*(|p.1|/|p.2|)^(c^2-1/2) ∧
      (∫ s in p.1..p.2, ∫ t in s..p.2, outgoingII2 G r f c (s,t)) ≤
        C*r p*|p.1|^(1+δ/2)*Real.sqrt (|Real.log (|p.1|)|) ∧
      energy G f p ≤ (1/2)*(r p*|p.1|^δ) := by
  obtain ⟨CR, _hCR, UR, hUR, hRadius⟩ :=
    mainPropositionRegionI_improveA3_dvr c Λ hΛ (by linarith only [hc]) hc1
  let C_A3 := max 1 CR
  have hC_A3 : 1 ≤ C_A3 := le_max_left _ _
  obtain ⟨C, hC, UA, hUA, hA1Bounds⟩ :=
    mainPropositionRegionI_improveA1_errorBounds_A3 c Λ hΛ hc hc1 C_A3 hC_A3
  let U := min UR UA
  have hU : 0 < U := lt_min hUR hUA
  have hUUR : U ≤ UR := min_le_left _ _
  have hUUA : U ≤ UA := min_le_right _ _
  refine ⟨C_A3, hC_A3, C, hC, U, hU, ?_⟩
  intro uIn huIn lo hi huLo hlo hhi G δ Ω r φ hs hdata hA1 hγ hrad hA3
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huIn.1, hUUR], huIn.2⟩
  have huA : uIn ∈ Ico (-UA) 0 := ⟨by linarith only [huIn.1, hUUA], huIn.2⟩
  have hR := hRadius uIn huR lo hi huLo hlo hhi Ω r φ hs hdata hγ hrad hA3
  have hpR : ∀ p ∈ G, |partialV G r p-1/2| ≤
      C_A3*(r p)^2*(|p.1|/|p.2|)^(c^2) := by
    intro p hp
    have hh := (hR p hp).2.2.1
    have hm := mul_le_mul_of_nonneg_right (le_max_right 1 CR)
      (show 0 ≤ (r p)^2*(|p.1|/|p.2|)^(c^2) by positivity)
    dsimp only [C_A3]
    nlinarith only [hh, hm]
  have hqR : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C_A3*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) := by
    intro p hp
    have hr0 := (hdata.1 p hp).1
    exact ((hR p hp).2.2.2.2.2.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 CR) (by positivity))
  have hrrR : ∀ p ∈ G, |r p-garfinkleR p| ≤
      C_A3*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) := by
    intro p hp
    have hr0 := (hdata.1 p hp).1
    exact ((hR p hp).2.2.2.2.2.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 CR) (by positivity))
  exact ⟨fun p hp => ⟨hpR p hp, hqR p hp, hrrR p hp⟩,
    hA1Bounds uIn huA lo hi huLo hlo hhi Ω r φ hs hdata hA1 hpR hqR hrrR⟩

end CriticalCollapse.Ria279
