module

public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits
public import CriticalCollapse.Proofs.LocexRi184.ThirdRadius

@[expose] public section
namespace CriticalCollapse.Riasm275.MetricBridge
open Set Filter Topology Ri211 Riabc272 CentreExt

/-- Graph node RIA-SG, regular-centre bridge (RI-GAPS-A L19-L31): every
compact centre interval has a positive outward tube inside Region I. The
width is an auxiliary local geometric choice, not a new node threshold. -/
theorem region_centre_tube {d K uIn s : ℝ} (hd : 0 ≤ d) (hK : 0 < K)
    (huIn : uIn < 0) (hs : s < 0) (hP1 : K*|uIn|^(d+1) < 1) :
    ∃ h > 0, ∀ t ∈ Icc uIn s, ∀ z ∈ Icc 0 h, (t,t+z) ∈ regionK d K uIn := by
  let h := |s| *(1-K*|uIn|^(d+1))/2
  have hsabs : 0 < |s| := abs_pos.mpr hs.ne
  have hf : 0 < 1-K*|uIn|^(d+1) := by linarith
  have hh : 0 < h := by
    dsimp [h]
    exact div_pos (mul_pos hsabs hf) (by norm_num)
  refine ⟨h,hh,?_⟩
  intro t ht z hz
  have ht0 : t < 0 := ht.2.trans_lt hs
  have hT : 0 < |t| := abs_pos.mpr ht0.ne
  have habsU : |t| ≤ |uIn| := by
    rw [abs_of_neg ht0,abs_of_neg huIn]
    linarith [ht.1]
  have habsS : |s| ≤ |t| := by
    rw [abs_of_neg ht0,abs_of_neg hs]
    linarith [ht.2]
  have hweight : K*|t|^(d+1) ≤ K*|uIn|^(d+1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habsU (by positivity)) hK.le
  have hpow : |t|^(d+2) = |t|^(d+1)*|t| := by
    rw [show d+2=(d+1)+1 by ring,Real.rpow_add hT,Real.rpow_one]
  have hg1 := mul_le_mul_of_nonneg_right hweight (abs_nonneg t)
  have hg2 := mul_le_mul_of_nonneg_right habsS (by linarith : 0 ≤ 1-K*|uIn|^(d+1))
  refine ⟨ht.1,ht0,by linarith [hz.1],?_⟩
  rw [hpow]
  have htAbs := abs_of_neg ht0
  have hzbound : z ≤ |s| *(1-K*|uIn|^(d+1))/2 := hz.2
  nlinarith [hg1,hg2]

/-- Graph node RIA-SG, regular-centre bridge (RI-GAPS-A L135-L136):
the radial radius jet is -2 Lambda on Region I. This specializes the landed
RIA-JET calculation using a proved tube, with no tube or jet hypothesis
added to the source solution. -/
theorem radius_third_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    DoubleNull.partialRho (regionK (c^2) K uIn)
      (DoubleNull.partialRho (regionK (c^2) K uIn)
        (DoubleNull.partialRho (regionK (c^2) K uIn) r)) (t,t) = -2*Λ ∧
    partialU (regionK (c^2) K uIn)
      (partialU (regionK (c^2) K uIn) (partialU (regionK (c^2) K uIn) r)) (t,t) = Λ/4 ∧
    partialU (regionK (c^2) K uIn)
      (partialU (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r)) (t,t) = -Λ/4 ∧
    partialU (regionK (c^2) K uIn)
      (partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r)) (t,t) = Λ/4 ∧
    partialV (regionK (c^2) K uIn)
      (partialV (regionK (c^2) K uIn) (partialV (regionK (c^2) K uIn) r)) (t,t) = -Λ/4 := by
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  let s := t/2
  have hs0 : s < 0 := by dsimp [s]; linarith [ht.2]
  have hus : uIn < s := by dsimp [s]; linarith [ht.1,ht.2]
  obtain ⟨h,hh,htube⟩ := region_centre_tube (sq_nonneg c) hK huIn hs0 hP1
  have hdiag (z : ℝ) (hz : z ∈ Icc uIn s) : (z,z) ∈ regionK (c^2) K uIn :=
    riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ⟨hz.1,hz.2.trans_lt hs0⟩
  let C : J0c.RegularCentre := {
    D := regionK (c^2) K uIn, a := uIn, b := s, h := h, Λ := Λ,
    radius := r, scalar := φ, lapse := Ω, hab := hus, hb := hs0, hh := hh,
    unique := hs.2.1, radiusC2 := hs.2.2.2.1.of_le (by norm_num),
    scalarC2 := hs.2.2.2.2.1, segment := htube,
    radiusZero := fun z hz => (hcentre z (hdiag z hz)).1,
    radiusV := fun z hz => (hcentre z (hdiag z hz)).2.1,
    waveScalar := fun p hp => (hs.2.2.2.2.2.2 p hp).1,
    waveRadius := fun p hp => (hs.2.2.2.2.2.2 p hp).2.1 }
  exact LocexRi184.riaJet_radiusThird C hs.2.2.2.1 (hs.2.2.1.of_le (by norm_num))
    (fun z hz => (hcentre z (hdiag z hz)).2.2.1)
    ⟨ht.1,by dsimp [C,s]; linarith [ht.2]⟩

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.822-828,L817-L820):
all lapse second jets at the centre follow from the wave equation and the
differentiated zero first jets. These are the Cartesian metric's radial
quadratic coefficients; no second-jet condition is assumed. -/
theorem lapse_second_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    partialU D (partialU D Ω) (t,t) = partialU D φ (t,t)*partialV D φ (t,t)-Λ/2 ∧
    partialU D (partialV D Ω) (t,t) = -partialU D φ (t,t)*partialV D φ (t,t)+Λ/2 ∧
    partialV D (partialV D Ω) (t,t) = partialU D φ (t,t)*partialV D φ (t,t)-Λ/2 := by
  let D := regionK (c^2) K uIn
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hdiag : {z : ℝ | (z,z) ∈ D} = Ico uIn 0 := by
    ext z
    exact ⟨fun hz => ⟨hz.1,hz.2.1⟩,
      fun hz => riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 hz⟩
  have hdiagDiff : UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ D} t := by
    rw [hdiag]
    exact uniqueDiffOn_Ico uIn 0 t ht
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hΩu : ∀ z, (z,z) ∈ D → partialU D Ω (z,z) = 0 := by
    intro z hz
    obtain ⟨_,_,_,_,_,hu,_⟩ := hdata.2 (z,z) hz rfl
    exact hu
  have hΩv : ∀ z, (z,z) ∈ D → partialV D Ω (z,z) = 0 := by
    intro z hz
    obtain ⟨_,_,_,_,_,_,hv⟩ := hdata.2 (z,z) hz rfl
    exact hv
  have hΩ1 := (hcentre t hp).2.2.1
  have hΩd := hs.2.2.1.differentiableOn (by norm_num)
  have hud := (Calc.contDiffOn_partialU (n := 1) hs.2.1 hs.2.2.1).differentiableOn one_ne_zero
  have hvd := (Calc.contDiffOn_partialV (n := 1) hs.2.1 hs.2.2.1).differentiableOn one_ne_zero
  have htu := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hud _ hp) hΩu hdiagDiff (hs.2.1 _ hp) hp
  have htv := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hvd _ hp) hΩv hdiagDiff (hs.2.1 _ hp) hp
  have hcomm := Calc.partialV_partialU_comm hs.2.1
    (region_subset_closure_interior (sq_nonneg c) hK huIn hP1) hs.2.2.1 hp
  have hlogv : EqOn (partialV D (fun q => Real.log (Ω q)))
      (fun q => (Ω q)⁻¹*partialV D Ω q) D := by
    intro q hq
    exact coordinatePartial_log (hs.2.1 q hq) (hΩd q hq)
      (hs.2.2.2.2.2.1 q hq).ne' 1
  have hloguv := Calc.partialU_congr hlogv hp
  have hquot := coordinatePartial_inv_mul (hs.2.1 _ hp) (hΩd _ hp) (hvd _ hp)
    (hs.2.2.2.2.2.1 _ hp).ne' 0
  dsimp only [D] at hΩu hΩv
  simp [coordinatePartial,hΩ1,hΩu t hp] at hquot
  rw [hquot] at hloguv
  have hw := (hs.2.2.2.2.2.2 _ hp).2.2.1
  rw [hloguv,hΩ1] at hw
  change partialU D (partialU D Ω) (t,t) = _ ∧
    partialU D (partialV D Ω) (t,t) = _ ∧ partialV D (partialV D Ω) (t,t) = _
  rw [hcomm] at htu
  dsimp only [D] at *
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Graph node RIA-SG, regular-centre bridge (arXiv v1 L.866-882):
all second radius jets vanish on Region I's centre, derived from the
constant first centre jets and the undivided radius wave equation. -/
theorem radius_second_region {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t)
    {t : ℝ} (ht : t ∈ Ico uIn 0) :
    let D := regionK (c^2) K uIn
    partialU D (partialU D r) (t,t) = 0 ∧ partialU D (partialV D r) (t,t) = 0 ∧
    partialV D (partialU D r) (t,t) = 0 ∧ partialV D (partialV D r) (t,t) = 0 := by
  let D := regionK (c^2) K uIn
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hp : (t,t) ∈ D := riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hdiag : {z : ℝ | (z,z) ∈ D} = Ico uIn 0 := by
    ext z
    exact ⟨fun hz => ⟨hz.1,hz.2.1⟩,
      fun hz => riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 hz⟩
  have hdiagDiff (z : ℝ) (hz : (z,z) ∈ D) :
      UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} z := by
    rw [hdiag]
    exact uniqueDiffOn_Ico uIn 0 z (by rw [← hdiag]; exact hz)
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hzero (z : ℝ) (hz : (z,z) ∈ D) := (hcentre z hz).1
  have hu (z : ℝ) (hz : (z,z) ∈ D) : partialU D r (z,z) = -1/2 :=
    partialU_eq_neg_half_of_centre (hr1.differentiableOn one_ne_zero _ hz)
      hzero hz (hdiagDiff z hz) (hcentre z hz).2.1
  have hv (z : ℝ) (hz : (z,z) ∈ D) : partialV D r (z,z) = 1/2 := (hcentre z hz).2.1
  have hud := (Calc.contDiffOn_partialU (n := 1) hs.2.1 hr2).differentiableOn one_ne_zero
  have hvd := (Calc.contDiffOn_partialV (n := 1) hs.2.1 hr2).differentiableOn one_ne_zero
  have htu := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hud _ hp) hu (hdiagDiff t hp) (hs.2.1 _ hp) hp
  have htv := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    (hvd _ hp) hv (hdiagDiff t hp) (hs.2.1 _ hp) hp
  have hcomm := Calc.partialV_partialU_comm hs.2.1
    (region_subset_closure_interior (sq_nonneg c) hK huIn hP1) hr2 hp
  have hw := (hs.2.2.2.2.2.2 _ hp).2.1
  rw [hzero t hp] at hw
  dsimp only [D] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end CriticalCollapse.Riasm275.MetricBridge
