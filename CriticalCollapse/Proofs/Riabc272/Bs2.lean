module

public import CriticalCollapse.Proofs.Riabc272.Bs2Parts
public import CriticalCollapse.Proofs.Riabc272.GammaTriangle

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Geom LocRi191 CentreExt GarfExact Ri211

/-- Graph node RIA-BC, full BS2: every source
bootstrap set improves all three truncated functionals to one half, with
no improvement estimate assumed as a premise. -/
theorem riaBc_bs2 {Λ c K uIn s X₂ : ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 2 Λ (kM uIn s X₂) (dataM uIn s X₂)
      centerLine (phiCenterLog c) Ωd rd φd)
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (hus : uIn < s) (hs : s < 0)
    (hdata : HasCenterData d.domain (phiCenterLog c) d.lapse d.radius d.scalar)
    (hD0 : d.domain ⊆ D0)
    {G : Set (ℝ × ℝ)} (hG : G ⊆ d.domain ∩ regionCut (c^2) K uIn s)
    (hGp : IsBPast (kM uIn s X₂) G)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    (hq : ∀ i, ∀ p ∈ G, bootstrapQ c d.domain d.lapse d.radius d.scalar i p ≤ 1) :
    ∀ i, ∀ p ∈ G, bootstrapQ c d.domain d.lapse d.radius d.scalar i p ≤ 1/2 := by
  have hparts := riaBc_bs2_radius_energy d hΛ hc hc1 hK hus hs hdata hD0 hG hGp hcut hq
  have huIn : uIn < 0 := hus.trans hs
  have hGD : G ⊆ d.domain := fun p hp => (hG hp).1
  have hGR : G ⊆ regionK (c^2) K uIn := fun p hp => (hG hp).2.1
  have hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G := by
    intro p hp q hqT
    have hpK := hGp.1 hp
    have hqK : q ∈ kM uIn s X₂ :=
      ⟨hpK.1.trans hqT.1,hqT.2.1.trans (hqT.2.2.trans (hG hp).2.2),
        hqT.2.1,hqT.2.2.trans hpK.2.2.2⟩
    exact hGp.2 p hp q hqK ⟨hqT.1,hqT.2.2⟩
  have hcond := riaBc_threshold_conditions hΛ hc hc1 hK (abs_nonneg uIn) hcut
  have hβ : 0 ≤ (2-c^2*(c^2+1))/2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-c^2) (by positivity : 0 ≤ c^2+2)]
  have hrad := riaBc_bootstrap_radius d.solution hGD hGR hpast
    (fun t ht => (hdata.1 (t,t) (hGD ht)).2.mpr rfl) huIn hβ hcond.2.1 (hq 2)
  have hΩ := riaBc_bootstrap_lapse d.solution hGD hGR hK huIn hβ hcond.2.1
    (fun p hp => ⟨(hrad p hp).1,(hrad p hp).2.1⟩) (hq 1)
  have herr := riaBc_radius_errors hΛ hc hc1 d.solution hdata hD0
    (riaBc_centreTrace_uniqueDiff d hus) hGD (hGD.trans hD0) hpast hΩ
  have hC0 : 0 ≤ radiusConstant Λ (c^2) := by unfold radiusConstant; positivity
  have hCG : 0 ≤ gammaConstant Λ (c^2) K := (riaBc_constants_positive hK).2.2.le
  intro i
  fin_cases i
  · exact fun p hp => (hparts p hp).1
  · intro p hp
    by_cases he : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      rw [ep,riaBc_bs1 d.solution hdata hD0 (by rw [← ep]; exact hGD hp)]
      norm_num
    · have hpR := hGR hp
      have hlt : p.1 < p.2 := lt_of_le_of_ne hpR.2.2.1 he
      have hv : p.2 < 0 := (hG hp).2.2.trans_lt hs
      have hu : p.1 < 0 := hpR.2.1
      have hU : |p.1| ≤ |uIn| := by rw [abs_of_neg hu,abs_of_neg huIn]; linarith only [hpR.1]
      let T := centreTriangle p.1 p.2
      have hT : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle hlt
      have hTG : T ⊆ G := hpast p hp
      have hTD : T ⊆ d.domain := hTG.trans hGD
      have hsT := Model2.isDoubleNullSolution_mono d.solution hTD hT
      have hdataT := hasCenterData_restrict d.solution hdata hTD hT
      have eV (q : ℝ × ℝ) (hqT : q ∈ T) : partialV T d.radius q = partialV d.domain d.radius q :=
        Model2.partialV_subset hTD hT hqT
          (d.solution.2.2.2.1.differentiableOn (by norm_num) q (hTD hqT))
      have hE : energy T (fun q => d.scalar q-phi c q) p ≤
          energyConstant Λ (c^2) K*(d.radius p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) := by
        rw [riaBc_energy_restrict
          ((d.solution.2.2.2.2.1.of_le (by norm_num)).sub
            (((garfExact_smooth c).2.of_le (by norm_num)).mono hD0)) hlt hTD]
        exact (hparts p hp).2.2
      have hKbound : K*|p.1|^(c^2+2) ≤ |p.2| := by
        rw [abs_of_neg hv]
        linarith only [hpR.2.2.2]
      have hgam := riaBc_gamma_triangle hΛ hc hc1 hK hlt hv hsT hdataT (hU.trans hcut) hKbound
        (fun q hqT => by rw [eV q hqT]; exact (hrad q (hTG hqT)).1)
        (fun q hqT => (hrad q (hTG hqT)).2.2.2.1)
        (fun q hqT => by rw [eV q hqT]; exact (herr q (hTG hqT)).1)
        (fun q hqT => (herr q (hTG hqT)).2.2.trans (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
            (min_le_left ((d.radius q)^3*(|q.1|/|q.2|)^(c^2)) ((d.radius q)^2*|q.1|)) hC0)) hE
      have hpT : p ∈ T := ⟨le_rfl,hlt.le,le_rfl⟩
      rw [eV p hpT] at hgam
      change |Real.log (d.lapse p/max (partialV d.domain d.radius p) (1/8))-Real.log (gamma c p)|/
        |p.1|^((2-c^2*(c^2+1))/2) ≤ 1/2
      rw [(hrad p hp).2.2.2.2.2]
      have hw : 0 < |p.1|^((2-c^2*(c^2+1))/2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
      apply (div_le_iff₀ hw).2
      have hcoef := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hU hβ) hCG).trans hcond.2.2.2.2.2.2
      have hm := mul_le_mul_of_nonneg_right hcoef hw.le
      have hew : |p.1|^(2-c^2*(c^2+1)) = (|p.1|^((2-c^2*(c^2+1))/2))^2 := by
        conv_rhs => rw [← Real.rpow_two,← Real.rpow_mul (abs_nonneg p.1)]
        congr 1
        ring
      rw [hew] at hgam
      nlinarith only [hgam,hm]
  · exact fun p hp => (hparts p hp).2.1

end CriticalCollapse.Riabc272
