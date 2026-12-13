module

public import CriticalCollapse.Proofs.Riabc272.Cut
public import CriticalCollapse.Proofs.Riabc272.LocalTransfer
public import CriticalCollapse.Proofs.Riabc272.RegionRegular

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Geom LocRi191 Gcc258 Ri211 GarfExact CentreExt

/-- Graph node RIA-BC, global bootstrap and energy bounds: every source Region I solution has the proved cutoff bounds,
transported through closed centre-triangle uniqueness. This supplies the
three one-half bootstrap bounds and the exact C_E estimate globally. -/
theorem riaBc_global_bounds {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn,
      (∀ i, bootstrapQ c (regionK (c^2) K uIn) Ω r φ i p ≤ 1/2) ∧
      energy (regionK (c^2) K uIn) (fun q => φ q-phi c q) p ≤
        energyConstant Λ (c^2) K*(r p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) ∧
      (p.1 = p.2 → partialV (regionK (c^2) K uIn) r p = 1/2 ∧
        φ p = phiCenterLog c p.1 ∧
        partialU (regionK (c^2) K uIn) φ p = deriv (phiCenterLog c) p.1/2 ∧
        partialV (regionK (c^2) K uIn) φ p = deriv (phiCenterLog c) p.1/2 ∧
        Ω p = 1 ∧ partialU (regionK (c^2) K uIn) Ω p = 0 ∧
        partialV (regionK (c^2) K uIn) Ω p = 0) := by
  let R := regionK (c^2) K uIn
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hR0 : R ⊆ D0 := by
    intro p hp
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  intro p hp
  obtain ⟨a,b,hab,hpT,hTR⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 p hp
  have hvR : (a,b) ∈ R := hTR ⟨le_rfl,hab.le,le_rfl⟩
  obtain ⟨s,hsI,hbs,hvP⟩ := riaBc_cut_exhausts hK huIn hvR
  have hus : uIn < s := by linarith [hsI.1]
  obtain ⟨η,hη,XL,d,hd,hdata,hD0,hPD,hq⟩ := riaBc_cut (c := c) hΛ hc hc1 hK hus hsI.2 hcut
  let T := centreTriangle a b
  have hTP : T ⊆ regionCut (c^2) K uIn s := fun q hqT => ⟨hTR hqT,hqT.2.2.trans hbs.le⟩
  have hTD : T ⊆ d.domain := hTP.trans hPD
  have htri {q : ℝ × ℝ} (hq : q ∈ T) : centreTriangle q.1 q.2 ⊆ T :=
    fun z hz => ⟨hq.1.trans hz.1,hz.2.1,hz.2.2.trans hq.2.2⟩
  have heq (q : ℝ × ℝ) (hqT : q ∈ T) : Ω q = d.lapse q ∧ r q = d.radius q ∧ φ q = d.scalar q := by
    exact gtContC_compareAt hΛ hs d.solution hqT.2.1
      ((htri hqT).trans hTR) ((htri hqT).trans hTD) hpos
      (fun z hz hlt => d.positive z hz hlt.ne)
      (fun t ht => hcentre t (hTR (htri hqT ⟨ht.1,le_rfl,ht.2⟩)))
      (fun t ht => d.centre (t,t) ⟨hTD (htri hqT ⟨ht.1,le_rfl,ht.2⟩),rfl⟩)
  have hΩ : EqOn Ω d.lapse T := fun q hqT => (heq q hqT).1
  have hr : EqOn r d.radius T := fun q hqT => (heq q hqT).2.1
  have hφ : EqOn φ d.scalar T := fun q hqT => (heq q hqT).2.2
  have htrans := riaBc_functionals_agree (c := c) hab hs d.solution hR0 hD0 hTR hTD hΩ hr hφ p hpT
  have hTp : IsBPast (kM uIn s (s+η)) T := by
    refine ⟨fun q hqT => d.sub (hTD hqT),?_⟩
    intro q hq z hz hle
    exact ⟨hq.1.trans hle.1,hz.2.2.1,hle.2.trans hq.2.2⟩
  have hparts := riaBc_bs2_radius_energy d hΛ hc hc1 hK hus hsI.2 hdata hD0
    (fun q hqT => ⟨hTD hqT,hTP hqT⟩) hTp hcut
    (fun i q hqT => (hq i q (hTP hqT)).trans (by norm_num : (1/2:ℝ) ≤ 1))
  refine ⟨fun i => (htrans.1 i).trans_le (hq i p (hTP hpT)),?_,?_⟩
  · rw [htrans.2,hr hpT]
    exact (hparts p hpT).2.2
  · intro he
    have hcs := hdata.2 p (hTD hpT) he
    have hT := uniqueDiffOn_centreTriangle hab
    have hjr := riaBc_firstDerivatives_agree hT hTR hTD
      (hs.2.2.2.1.of_le (by norm_num)) (d.solution.2.2.2.1.of_le (by norm_num)) hr
    have hjφ := riaBc_firstDerivatives_agree hT hTR hTD
      (hs.2.2.2.2.1.of_le (by norm_num)) (d.solution.2.2.2.2.1.of_le (by norm_num)) hφ
    have hjΩ := riaBc_firstDerivatives_agree hT hTR hTD
      (hs.2.2.1.of_le (by norm_num)) (d.solution.2.2.1.of_le (by norm_num)) hΩ
    exact ⟨(hjr.2 hpT).trans hcs.1,(hφ hpT).trans hcs.2.1,
      (hjφ.1 hpT).trans hcs.2.2.1,(hjφ.2 hpT).trans hcs.2.2.2.1,
      (hΩ hpT).trans hcs.2.2.2.2.1,(hjΩ.1 hpT).trans hcs.2.2.2.2.2.1,
      (hjΩ.2 hpT).trans hcs.2.2.2.2.2.2⟩

/-- Graph node RIA-BC, full global centre data: all frozen centre derivative clauses hold for the assembled
solution, by transport from an actual artificial-cone development. -/
theorem riaBc_global_centerData {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ := by
  have H := riaBc_global_bounds hΛ hc hc1 hK huIn hcut hs hpos hcentre
  refine ⟨?_,?_⟩
  · intro p hp
    by_cases he : p.1 = p.2
    · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      have hr0 : r p = 0 := by
        rw [ep]
        exact (hcentre p.1 (by rw [← ep]; exact hp)).1
      exact ⟨hr0.ge,fun _ => he,fun _ => hr0⟩
    · have hrp := hpos p hp (lt_of_le_of_ne hp.2.2.1 he)
      exact ⟨hrp.le,fun hz => (hrp.ne' hz).elim,fun h => (he h).elim⟩
  · intro p hp he
    exact (H p hp).2.2 he

end CriticalCollapse.Riabc272
