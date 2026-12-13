module

public import CriticalCollapse.Proofs.Skel.IIF_GAM
public import CriticalCollapse.Proofs.Skel.IIF_PHI
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null
import CriticalCollapse.Proofs.EpsChainB.C1Weights
import CriticalCollapse.Proofs.EpsChainB.FirstStripWeights
import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
import CriticalCollapse.Proofs.Model2.Displays
import CriticalCollapse.Proofs.NCData.DifferenceOperators

import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.MatchingData
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BackgroundCoefficients
import CriticalCollapse.Proofs.CondO2_BOOT.PrescribedSlope
import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData O2Chain EpsChainB

set_option autoImplicit false

private theorem incoming_cutoff {U U' u : ℝ} (hUU' : U ≤ U')
    (hu : u ∈ Ico (-U) 0) : u ∈ Ico (-U') 0 :=
  ⟨(neg_le_neg hUU').trans hu.1, hu.2⟩

private theorem epsilon_cutoff {E E' e ε : ℝ} (hEE' : E ≤ E')
    (hε : ε ∈ Ioo 0 (min E e)) : ε ∈ Ioo 0 (min E' e) :=
  ⟨hε.1, hε.2.trans_le (min_le_min_right e hEE')⟩

private theorem positive_chartVPartial {m q : ℝ} {D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hm : 0 < m) (hv : p.2 < 0)
    (hf : 0 < partialV D f p) : 0 < chartVPartial m q D f p :=
  mul_pos (mul_pos (mul_pos (by norm_num) hm)
    (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)) hf

/-- The three reviewed first-strip estimates give the six double-null C¹
bounds of the Region II epsilon proposition (source lines 2609–2611). -/
theorem P_region_ii_epsilon_part_1_proposition_c1_difference_double_null_of_skel
    (h_IIF_GAM : Skel.IIF_GAM) (h_IIF_PHI : Skel.IIF_PHI) (h_IIF_R : Skel.IIF_R) :
    Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null := by
  intro n hn Λ hΛ c α
  obtain ⟨ηr, hηr, hηrCap, radius⟩ := h_IIF_R n hn Λ hΛ
  obtain ⟨ηp, hηp, _, scalar⟩ := h_IIF_PHI n hn Λ hΛ
  obtain ⟨ηg, hηg, _, lapse⟩ := h_IIF_GAM n hn
  let η₀ := min ηr (min ηp ηg)
  refine ⟨min η₀ 1, lt_min (lt_min hηr (lt_min hηp hηg)) one_pos,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hηrCap, ?_⟩
  intro η hηAll θ C₀ hC₀ Cb₁ hCb₁
  have hη : η ∈ Ioc 0 η₀ := ⟨hηAll.1,hηAll.2.trans (min_le_left _ _)⟩
  obtain ⟨M,hM,UM,hUM,EM,hEM,HM⟩ := firstStrip_c1MatchingAndAnchor hn hΛ
    ⟨hηAll.1,hηAll.2.trans (min_le_right _ _)⟩
  obtain ⟨A,hA,UA,hUA,EA,hEA,HA⟩ := firstStrip_c1BackgroundCoefficients hn hΛ
  obtain ⟨Us,hUs,Es,hEs,prescribedGeometry⟩ := firstStrip_prescribedGeometry_slope hn hΛ
  let B := max A M
  have hAB : A ≤ B := le_max_left _ _
  have hMB : M ≤ B := le_max_right _ _
  have hB := hA.trans_le hAB
  have hηrp : η ≤ min ηp ηg := hη.2.trans (min_le_right _ _)
  have hc : c^2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hθ : 0 < θ := div_pos hη.1 (mul_pos (by norm_num) hnR)
  obtain ⟨hθη, h2θη, hQexp⟩ := c1Exponent_margins hn hc hη.1.le
  obtain ⟨Cr, hCr, Ur, hUr, Er, hEr, hErCap, radius⟩ :=
    radius η ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ C₀ hC₀
  obtain ⟨Cp, hCp, Up, hUp, Ep, hEp, _, scalar⟩ :=
    scalar η ⟨hη.1, hηrp.trans (min_le_left _ _)⟩ B hB C₀ hC₀ Cb₁ hCb₁ Cr hCr
  -- The lapse interface uses one constant for the background and difference rows.
  let Bg := B + 2 * C₀ + Cr + Cp
  have hBg : 0 < Bg := by dsimp [Bg]; positivity
  have hBBg : B ≤ Bg := by dsimp [Bg]; linarith
  have hC₀Bg : 2 * C₀ ≤ Bg := by dsimp [Bg]; linarith
  have hCrBg : Cr ≤ Bg := by dsimp [Bg]; linarith
  have hCpBg : Cp ≤ Bg := by dsimp [Bg]; linarith
  obtain ⟨Cg, hCg, Ug, hUg, Eg, hEg, _, lapse⟩ :=
    lapse Λ hΛ η ⟨hη.1, hηrp.trans (min_le_right _ _)⟩ Bg hBg
  obtain ⟨Ugeo, hUgeo, geometry⟩ := firstStripV_powerGeometry n hn c Λ hΛ hc
  let U := min Ur (min Up (min Ug Ugeo))
  let E := min Er (min Ep Eg)
  let Kr := Cr * θ⁻¹
  let Kp := Cp * θ⁻¹^2 * max 1 (Cp * η⁻¹)
  let C := Kr + Kp + Cg
  have hKr : 0 < Kr := mul_pos hCr (inv_pos.mpr hθ)
  have hKp : 0 < Kp := by
    exact mul_pos (mul_pos hCp (pow_pos (inv_pos.mpr hθ) _))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hKrC : Kr ≤ C := by dsimp [C]; linarith
  have hKpC : Kp ≤ C := by dsimp [C]; linarith
  have hCgC : Cg ≤ C := by dsimp [C]; linarith
  have hU := lt_min hUr (lt_min hUp (lt_min hUg hUgeo))
  have hE := lt_min hEr (lt_min hEp hEg)
  refine ⟨C, by dsimp [C]; positivity,
    min (min U (min UA UM)) Us, lt_min (lt_min hU (lt_min hUA hUM)) hUs,
    min (min E (min EA EM)) Es, lt_min (lt_min hE (lt_min hEA hEM)) hEs,
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))).trans hErCap, ?_⟩
  intro uIn huInAll V₀ hV₀ Ωb rb φb hSolb hCenter ε hεAll d S T D Ω r φ De Ωe re φe
    hSD hID hsol3 hce htr γ γe dv dve ell hpos hLog inv R Φ scaled P Q ΔuR ΔVuR hEnergy
  let X := fun u : ℝ => |u|^(c^2 + 2)
  let Y := fun v : ℝ => |v|^(c^2)
  have huIn' := incoming_cutoff (min_le_left _ _) huInAll
  have hε' := epsilon_cutoff (min_le_left _ _) hεAll
  have huIn := incoming_cutoff (min_le_left U (min UA UM)) huIn'
  have hε := epsilon_cutoff (min_le_left E (min EA EM)) hε'
  have hSole := LocRi191.gtContU_solution_two hsol3
  have hTrace := (HM uIn (incoming_cutoff ((min_le_right _ _).trans (min_le_right _ _)) huIn')
    V₀ hV₀ Ωb rb φb hSolb hCenter ε (epsilon_cutoff ((min_le_right _ _).trans (min_le_right _ _)) hε')
    De Ωe re φe hID hsol3 hce htr).1
  have hb := HA uIn (incoming_cutoff ((min_le_right _ _).trans (min_le_left _ _)) huIn') V₀ hV₀ Ωb rb φb hSolb hCenter ε
    ⟨hε'.1,hε'.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hRows (p : ℝ × ℝ) (hp : p ∈ S) :
      0 < partialV D r p ∧ 0 < partialV De re p ∧
      |p.1| / 3 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU D r p| ≤ 1 ∧
      (X p.1 + Y p.2) / B ≤ dv p ∧ dv p ≤ B * (X p.1 + Y p.2) ∧
      γ p * dv p ≤ B * |p.1|^(c^2) ∧ γ p ≤ B * |p.1|^(c^2) / (X p.1 + Y p.2) ∧
      |partialU D φ p| ≤ B * |p.1|^(-(1 : ℝ)) ∧ |chartVPartial n (c^2) D φ p| ≤
        B * (|b0Vchart n p.2|^((n : ℝ)-1)*|p.1|^(-(1/2:ℝ)) + |p.1|^(c^2+1)) := by
    obtain ⟨_,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hb p hp
    refine ⟨h0,hpos p hp,h1,h2,h3,?_,?_,?_,?_,?_,?_⟩
    · exact (div_le_div_of_nonneg_left (by positivity) hA hAB).trans h4
    · exact h5.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
    · exact h6.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
    · exact h7.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAB (by positivity))
        (by positivity))
    · exact h8.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
    · exact h9.trans (mul_le_mul_of_nonneg_right hAB (by positivity))
  have hCurve : ∀ u ∈ Icc uIn (uEps ε),
        let p := (u, vCurve d Λ u)
        let δ₁ := 1 - α + (c^2 + 1) / 2
        |re p - r p| ≤ B * ε * (r p)^2 * |u| ∧
        |partialU De re p - partialU D r p| ≤ B * ε * r p * |u| ∧
        |partialV D φ p| ≤ B * |u|^(-(1 / 2 : ℝ)) * |p.2|^(-(1 / 2 : ℝ)) ∧
        |partialU De φe p - (1 - ε) * partialU D φ p| ≤ B * ε * |u|^(δ₁ - 4 * θ) ∧
        |partialV De φe p - (1 - ε) * partialV D φ p| ≤ B * ε *
          (|u|^(c^2 + 1) * |p.2|^(-(c^2)) * |u / p.2|^θ + |u|^(δ₁ - 4 * θ)) := by
    intro u hu' p δ₁
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hTrace u hu'
    have enlarge {z w : ℝ} (h : |z| ≤ M*w) : |z| ≤ B*w :=
      h.trans (mul_le_mul_of_nonneg_right hMB (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hM))
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [mul_assoc] using enlarge (by simpa only [mul_assoc] using h₁)
    · simpa only [mul_assoc] using enlarge (by simpa only [mul_assoc] using h₂)
    · simpa only [mul_assoc] using enlarge (by simpa only [mul_assoc] using h₃)
    · simpa only [mul_assoc] using enlarge (by simpa only [mul_assoc] using h₄)
    · simpa only [mul_assoc] using enlarge (by simpa only [mul_assoc] using h₅)
  have hε0 : 0 ≤ ε := hε.1.le
  have huTail : uIn ∈ Ico (-(min Up (min Ug Ugeo))) 0 :=
    incoming_cutoff (min_le_right _ _) huIn
  have huGeomTail : uIn ∈ Ico (-(min Ug Ugeo)) 0 :=
    incoming_cutoff (min_le_right _ _) huTail
  have hεTail : ε ∈ Ioo 0 (min (min Ep Eg) (eps1 uIn)) :=
    epsilon_cutoff (min_le_right _ _) hε
  have hεHalf : ε ≤ 1 / 2 := by
    have hεcap := (hε.2.trans_le ((min_le_left _ _).trans
      ((min_le_left _ _).trans hErCap))).le
    have hden : (2 : ℝ) ≤ 200 * (n : ℝ)^2 := by
      have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact hεcap.trans (one_div_le_one_div_of_le (by norm_num) hden)
  have hεOne : ε < 1 := hεHalf.trans_lt (by norm_num)
  have hWeights := geometry uIn (incoming_cutoff (min_le_right _ _) huGeomTail)
    ε ⟨hε.1, hεHalf⟩
  have hUnique := (prescribedGeometry uIn (incoming_cutoff (min_le_right _ _) huInAll)
    V₀ hV₀ Ωb rb φb hSolb hCenter ε (epsilon_cutoff (min_le_right _ _) hεAll)).1
  have hCenterI := LocRi191.hasCenterData_restrict hSole hce hID hUnique
  have hRadius := radius uIn (incoming_cutoff (min_le_left _ _) huIn)
    V₀ hV₀ Ωb rb φb hSolb hCenter ε (epsilon_cutoff (min_le_left _ _) hε)
    De Ωe re φe hSD hID hsol3 hCenterI htr hLog
  have hScalar := scalar uIn (incoming_cutoff (min_le_left _ _) huTail)
    V₀ hV₀ Ωb rb φb hSolb hCenter ε (epsilon_cutoff (min_le_left _ _) hεTail)
    De Ωe re φe hSD hSole
    (fun p hp => by
      obtain ⟨hvr, hvre, hrlo, hrhi, hur, _, hvhi, hγv, hγ, huφ, hvφ⟩ := hRows p hp
      exact ⟨hvr, hvre, hrlo, hrhi, hur, hγv, hvhi, hγ, huφ, hvφ⟩)
    hLog (fun u hu => (hCurve u hu).2.2)
    (fun z hz => ⟨(hRadius z hz).1, (hRadius z hz).2.2.1⟩) hEnergy
  have hd : 0 < d := mul_pos (sub_pos.mpr hεOne) (b0Par_c_pos n hn)
  have hIndex : 0 < RrChainC.firstStripIndex c ε :=
    (o2C2w_logChartRatio n hn c ε hc hε.1.le hεOne.le).1
  have hLapse := lapse uIn (incoming_cutoff (min_le_left _ _) huGeomTail)
    V₀ hV₀ Ωb rb φb hSolb hCenter ε (epsilon_cutoff (min_le_right _ _) hεTail)
    De Ωe re φe hSD hSole
    (fun p hp => by
      obtain ⟨hvr, hvre, hrlo, hrhi, _, hvlo, _, hγv, _, _, hvφ⟩ := hRows p hp
      obtain ⟨hLogγ, hLogdv⟩ := hLog p hp
      have hv : p.2 < 0 := hp.2.trans_lt
        (vCurveEps_neg c Λ ε _ hΛ hd.ne' (uEps_neg hε.1))
      have hu : p.1 < 0 := hp.1.2.1.trans_lt (uEps_neg hε.1)
      have huAbs : |p.1| ≤ 1 := (hWeights (toUV n p) ⟨p, hp, rfl⟩).2.2.2.1
      have hell : 0 ≤ ell p.1 := by
        have hlog := Real.log_nonneg (one_le_one_div (abs_pos.mpr hu.ne) huAbs)
        dsimp [ell]
        linarith
      have hLogFactor := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₀Bg hε.1.le) hell
      refine ⟨positive_chartVPartial hnR hv hvr, positive_chartVPartial hIndex hv hvre,
        ?_, hγv.trans ?_, hrlo, hrhi, hvφ.trans ?_,
        hLogγ.trans hLogFactor, hLogdv.trans hLogFactor⟩
      · change (X p.1 + |b0Vchart n p.2|^(2 * (n : ℝ) - 1)) / Bg ≤ dv p
        rw [MiscBGB.background_chart_power_weight hn]
        exact (div_le_div_of_nonneg_left (by dsimp [X]; positivity) hB hBBg).trans hvlo
      · gcongr
      · gcongr)
    (fun z hz => by
      refine ⟨(hRadius z hz).1.trans ?_, (hScalar z hz).2.1.trans ?_⟩
      · gcongr
      · have hz1 := (hWeights z hz).2.2.2.2.2.1
        have hz0 := (hWeights z hz).2.2.2.2.1
        have hℓ : 0 ≤ 1 + Real.log (1 / |z.2|) := by
          linarith [Real.log_nonneg (one_le_one_div hz0 hz1)]
        gcongr)
  intro z hz x y
  obtain ⟨_, _, hx, hx1, hy, _, _⟩ := hWeights z hz
  obtain ⟨hr, _, hδu, hδVu, _⟩ := hRadius z hz
  obtain ⟨hq, hp, hellV, _, _⟩ := hScalar z hz
  have hγ := (hLapse z hz).2
  have hRadiusWeight {a : ℝ} : Kr * ε * x^(a - θ) ≤ C * ε * x^(a - η) :=
    (linearWeight_weaken hx hx1 (sub_le_sub_left hθη a) hKr.le hε0).trans
      (by gcongr)
  refine ⟨hr.trans hRadiusWeight, hδu.trans hRadiusWeight, hδVu.trans ?_,
    hq.trans ?_, hp.trans ?_, hγ.trans ?_⟩
  · exact hRadiusWeight.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hCpK : Cp * θ⁻¹^2 ≤ Kp :=
      le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hqExp : 1 - α - η ≤ (c^2 - 1) / 2 - 2 * θ := hQexp
    calc
      _ ≤ Kp * ε * x^((c^2 - 1) / 2 - 2 * θ) := by gcongr
      _ ≤ Kp * ε * x^(1 - α - η) := linearWeight_weaken hx hx1 hqExp hKp.le hε.1.le
      _ ≤ _ := by gcongr
  · let L := max 1 (Cp * η⁻¹)
    have hxLoss : x^(c^2 + 1 - 2 * θ) ≤ L * x^(c^2 + 1 - η) :=
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 (sub_le_sub_left h2θη _)).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    have hyLoss : (1 + Real.log (1 / y)) * y^((n : ℝ) - 1) ≤
        L * y^((n : ℝ) - 1 - η) := calc
      _ ≤ (Cp * η⁻¹ * y^(-η)) * y^((n : ℝ) - 1) := by gcongr
      _ = (Cp * η⁻¹) * y^((n : ℝ) - 1 - η) := by
        rw [mul_assoc, ← Real.rpow_add hy]
        rw [show -η + ((n : ℝ) - 1) = (n : ℝ) - 1 - η by ring]
      _ ≤ _ := by gcongr; exact le_max_right _ _
    have hScalarWeight :
        x^(c^2 + 1 - 2 * θ) + (1 + Real.log (1 / y)) * y^((n : ℝ) - 1) * x^(-(1/2 : ℝ))
          ≤ L * (x^(c^2 + 1 - η) + y^((n : ℝ) - 1 - η) * x^(-(1/2 : ℝ))) := by
      rw [mul_add, ← mul_assoc]
      exact add_le_add hxLoss (mul_le_mul_of_nonneg_right hyLoss (by positivity))
    calc
      _ ≤ (Cp * θ⁻¹^2) * ε *
          (L * (x^(c^2 + 1 - η) + y^((n : ℝ) - 1 - η) * x^(-(1/2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hScalarWeight (by positivity)
      _ = Kp * ε * (x^(c^2 + 1 - η) + y^((n : ℝ) - 1 - η) * x^(-(1/2 : ℝ))) := by
        dsimp [Kp, L]
        ring
      _ ≤ _ := by gcongr
  · gcongr

end CriticalCollapse.Cond
