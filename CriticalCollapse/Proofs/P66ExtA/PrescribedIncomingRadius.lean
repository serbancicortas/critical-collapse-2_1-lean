module

public import CriticalCollapse.Proofs.RrChainD.StandingSecondStripIncomingBounds
public import CriticalCollapse.Proofs.P66ExtA.NativeStripTrace

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set B0 B0x287 Elem Geom LocRi191 Rrx294 RrChainD DoubleNull NCData Gcc258

set_option autoImplicit false

/-- P66-B and the STRIP2-CLOSE incoming radius terms. For the prescribed
mixed solution, the lower radius trace and its tangential derivative
satisfy the bounds needed to integrate to zero. The constants are
chosen before the initial cone and the perturbation. -/
theorem exteriorStrip_prescribedLowerRadius
    {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1/2 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ C > 0,
    ∀ a ∈ Ico (-U) (0 : ℝ), ∀ V₀ > (0 : ℝ),
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
        ∀ u ∈ Ico a 0, r (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
          φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n a V₀) r (u,b0VGamma n u) /
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
    ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 a)),
    let b := uEps eps
    let c := b0c n
    let v := epsilonSeam c Λ eps
    let center := phiCenterLog (cEps c eps)
    ∀ X : ℝ, v ≤ X →
    ∀ XL : ℝ → ℝ × ℝ × ℝ,
    ∀ {η : ℝ} {OD RD FD : ℝ × ℝ → ℝ},
    MixedData 3 Λ a b X η center XL OD RD FD →
    ∀ d : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine center
      (fun p => Real.exp (mixedDatum b center XL p).2.1)
      (fun p => (mixedDatum b center XL p).1) (fun p => (mixedDatum b center XL p).2.2),
    IsMaximalBackwardDevelopment d →
    (∀ w ∈ Icc b v,
      d.radius (b,w) = r (b,b0Vchart n w) ∧
      d.scalar (b,w) = (1-eps)*φ (b,b0Vchart n w)) →
    let R := fun u => d.radius (u,v)
    kM a b v ⊆ d.domain ∧
    ∀ u ∈ Icc a b,
      |R u+u/2| ≤ C*|u|^((1-eps)^2*c^2+2) ∧
      |derivWithin R (Icc a b) u+1/2| ≤ C*|u|^(2 : ℝ) := by
  obtain ⟨U,hU,hU1,e,he,he1,C,hC,H⟩ := strip2G_standingIncomingBounds hn hΛ
  obtain ⟨US,hUS,eS,heS,_,HSeam⟩ := strip2G_sourceSeamBetween n hn hΛ
  refine ⟨min U US,lt_min hU hUS,(min_le_left _ _).trans hU1,
    min e eS,lt_min he heS,(min_le_left _ _).trans he1,C,hC,?_⟩
  intro a ha V₀ hV₀ Ω r φ hBG eps hε b c v center X hvX XL η OD RD FD hData d hMax hTrace R
  have haU : a ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left U US)).trans ha.1,ha.2⟩
  have hεE : eps ∈ Ioo (0 : ℝ) (min e (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min (min_le_left e eS) le_rfl)⟩
  have haS : |a| ≤ US := by
    rw [abs_of_neg ha.2]
    exact (neg_le.mp ha.1).trans (min_le_right U US)
  have hεS : eps ≤ eS := (hε.2.trans_le (min_le_left _ _)).le.trans (min_le_right e eS)
  have ha1 : -1 < a := by linarith only [haU.1,hU1]
  have hab : a < b :=
    ((bn01_between_iff ha.2 ha1 hε.1).mpr (hε.2.trans_le (min_le_right _ _))).1
  have hb := uEps_neg hε.1
  have hbv : b < v := (HSeam a ha.2 haS eps hε.1 hεS hab).1
  obtain ⟨hCover,hRows⟩ :=
    H a haU V₀ hV₀ Ω r φ hBG eps hεE X hvX XL hData d hMax hTrace
  let Q := Icc a b ×ˢ Icc b v
  have hQ : Q ⊆ d.domain := fun p hp => hCover
    ⟨hp.1.1,hp.1.2,hp.1.2.trans hp.2.1,hp.2.2⟩
  have hUQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hbv)
  refine ⟨hCover,?_⟩
  intro u hu
  have huu : u < 0 := hu.2.trans_lt hb
  have hδ : eps ≤ 1 := (hεE.2.trans_le (min_le_left _ _)).le.trans (he1.trans (by norm_num))
  have hq : 0 ≤ c^2 := sq_nonneg _
  have hExp : (1-eps)^2*c^2+2 ≤ c^2+2 := by
    have hs : (1-eps)^2 ≤ 1 := by nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hδ)]
    linarith only [mul_le_mul_of_nonneg_right hs hq]
  have hu1 : |u| ≤ 1 := by rw [abs_of_neg huu]; linarith only [hu.1,haU.1,hU1]
  have h := hRows (fun _ => Model2.renormLapse d.domain d.lapse d.radius (b,v)) rfl u hu
  have hp : (u,v) ∈ Q := ⟨hu,hbv.le,le_rfl⟩
  have hr := d.solution.2.2.2.1.differentiableOn (by norm_num) (u,v) (hQ hp)
  have hSlice := Calc.hasDerivWithinAt_slice_partialU (show v ∈ Icc b v from hp.2) (hr.mono hQ)
  have hDeriv : derivWithin R (Icc a b) u = partialU d.domain d.radius (u,v) :=
    (hSlice.derivWithin (uniqueDiffOn_Icc hab u hu)).trans (Model2.partialU_subset hQ hUQ hp hr)
  refine ⟨?_,by rw [hDeriv]; simpa only [Real.rpow_two] using h.2.2.1⟩
  calc
    |R u+u/2| = |d.radius (u,v)-|u|/2| := by rw [abs_of_neg huu,neg_div]; simp only [R,sub_neg_eq_add]
    _ ≤ C*|u|^(c^2+2) := h.2.1
    _ ≤ C*|u|^((1-eps)^2*c^2+2) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr huu.ne) hu1 hExp) hC.le

end CriticalCollapse.P66ExtA
