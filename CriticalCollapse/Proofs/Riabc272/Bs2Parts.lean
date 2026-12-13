module

public import CriticalCollapse.Proofs.Riabc272.Bs3
public import CriticalCollapse.Proofs.Riabc272.Bs1
public import CriticalCollapse.Proofs.Riabc272.CentreData
public import CriticalCollapse.Proofs.Riabc272.RadiusErrors
public import CriticalCollapse.Proofs.Riabc272.Energy

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Geom LocRi191 CentreExt GarfExact Ri211

/-- Graph node RIA-BC, BS2 energy and radius:
on every source bootstrap set, q_1 and q_3 improve to one half, and the
source energy estimate holds with the exact C_E. This proves two of the
three BS2 improvements; it does not assert the missing q_2 clause. -/
theorem riaBc_bs2_radius_energy {Λ c K uIn s X₂ : ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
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
    ∀ p ∈ G,
      bootstrapQ c d.domain d.lapse d.radius d.scalar 0 p ≤ 1/2 ∧
      bootstrapQ c d.domain d.lapse d.radius d.scalar 2 p ≤ 1/2 ∧
      energy d.domain (fun q => d.scalar q-phi c q) p ≤
        energyConstant Λ (c^2) K*(d.radius p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) := by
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
  have hδ : 0 ≤ (1-c^2)*(3+2*c^2)/2 := by
    have h1c : 0 ≤ 1-c^2 := by linarith
    positivity
  have hrad := riaBc_bootstrap_radius d.solution hGD hGR hpast
    (fun t ht => (hdata.1 (t,t) (hGD ht)).2.mpr rfl) huIn hβ hcond.2.1 (hq 2)
  have hΩ := riaBc_bootstrap_lapse d.solution hGD hGR hK huIn hβ hcond.2.1
    (fun p hp => ⟨(hrad p hp).1,(hrad p hp).2.1⟩) (hq 1)
  have herr := riaBc_radius_errors hΛ hc hc1 d.solution hdata hD0
    (riaBc_centreTrace_uniqueDiff d hus) hGD (hGD.trans hD0) hpast hΩ
  have hsmall : radiusConstant Λ (c^2)*epsilonK (c^2) K uIn ≤ 1/64 := by
    have hh := hcond.2.2.2.1
    dsimp only [epsilonK]
    nlinarith only [hh]
  have hE := riaBc_energy_of_radius hΛ hc hc1 hK huIn
    (hcond.1.trans (min_le_left _ _)) d.solution hdata hD0 hGD hGR hpast hsmall
    (fun p hp => (herr p hp).1) (fun p hp => (herr p hp).2.1) (fun p hp => (herr p hp).2.2)
  have hC0 : 0 ≤ radiusConstant Λ (c^2) := by unfold radiusConstant; positivity
  have hCE : 0 ≤ energyConstant Λ (c^2) K := (riaBc_constants_positive hK).2.1.le
  intro p hp
  refine ⟨?_,?_,hE p hp⟩
  all_goals
    have hpR := hGR hp
    have hu : p.1 < 0 := hpR.2.1
    have hU : |p.1| ≤ |uIn| := by rw [abs_of_neg hu,abs_of_neg huIn]; linarith only [hpR.1]
    by_cases he : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      rw [ep,riaBc_bs1 d.solution hdata hD0 (by rw [← ep]; exact hGD hp)]
      norm_num
    · have hlt : p.1 < p.2 := lt_of_le_of_ne hpR.2.2.1 he
      have htri := (hpast p hp).trans hGD
      have hrc : d.radius (p.1,p.1) = 0 := (hdata.1 _ (htri (show (p.1,p.1) ∈ centreTriangle p.1 p.2 from ⟨le_rfl,le_rfl,hlt.le⟩))).2.mpr rfl
      have hr2 : ContDiffOn ℝ 2 d.radius d.domain := d.solution.2.2.2.1.of_le (by norm_num)
      have hnormal := riaBc_functionals_eq (c := c) (Ω := d.lapse) (φ := d.scalar)
        d.solution.2.1 hr2 hlt htri hrc (fun q hqT => (hrad q (hpast p hp hqT)).1)
      have hrp : 0 < d.radius p := d.positive p (hGD hp) he
      first
      | rw [hnormal.1]
        have hw : 0 < |p.1|^((1-c^2)*(3+2*c^2)/2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
        apply (div_le_iff₀ (mul_pos hrp hw)).2
        have hpw := Real.rpow_le_rpow (abs_nonneg _) hU hδ
        have hh := (mul_le_mul_of_nonneg_left hpw hCE).trans hcond.2.2.2.2.2.1
        have hm := mul_le_mul_of_nonneg_right hh (mul_nonneg hrp.le hw.le)
        have hew : |p.1|^(2*((1-c^2)*(3+2*c^2)/2)) = (|p.1|^((1-c^2)*(3+2*c^2)/2))^2 := by
          conv_rhs => rw [← Real.rpow_two,← Real.rpow_mul (abs_nonneg p.1)]
          congr 1
          ring
        have hEp := hE p hp
        rw [hew] at hEp
        nlinarith only [hm,hEp]
      | change |partialV d.domain d.radius p-1/2|/|p.1|^((2-c^2*(c^2+1))/2) ≤ 1/2
        have hw : 0 < |p.1|^((2-c^2*(c^2+1))/2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
        apply (div_le_iff₀ hw).2
        have hpw := Real.rpow_le_rpow (abs_nonneg _) hU hβ
        have hcoef := (mul_le_mul_of_nonneg_left hpw
          (mul_nonneg hC0 (Real.rpow_nonneg hK.le (-(c^2))))).trans hcond.2.2.2.2.1
        have hru : d.radius p ≤ |p.1| := by
          have hpv : p.2 < 0 := (hG hp).2.2.trans_lt hs
          have hh := (hrad p hp).2.2.2.1
          rw [abs_of_neg hu]
          linarith
        have hr2u : (d.radius p)^2 ≤ |p.1|^2 := by nlinarith [hrp,abs_nonneg p.1]
        have hpow : 0 ≤ (|p.1|/|p.2|)^(c^2) := Real.rpow_nonneg (by positivity) _
        have hweight := riaEs_region_weight (sq_nonneg c) hK hpR
        have hpbound := (herr p hp).1
        have hh1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr2u hpow) hC0
        have hh2 := mul_le_mul_of_nonneg_left hweight hC0
        have hm := mul_le_mul_of_nonneg_right hcoef hw.le
        have hew : |p.1|^(2-c^2*(c^2+1)) = (|p.1|^((2-c^2*(c^2+1))/2))^2 := by
          conv_rhs => rw [← Real.rpow_two,← Real.rpow_mul (abs_nonneg p.1)]
          congr 1
          ring
        dsimp only [epsilonK] at hh2
        rw [hew] at hh2
        nlinarith only [hpbound,hh1,hh2,hm]

end CriticalCollapse.Riabc272
