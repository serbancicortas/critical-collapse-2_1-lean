module

public import CriticalCollapse.Proofs.Riabc272.GlobalRadius

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set Ri211 GarfExact CentreExt LocRi191

/-- Graph node RIA-BC, original bootstrap bounds: the three untruncated source A1–A3 inequalities hold globally
with coefficient one half. The radius lower bound discharges both truncations. -/
theorem riaBc_global_bootstrap {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn,
      energy (regionK (c^2) K uIn) (fun q => φ q-phi c q) p ≤
        (1/2)*(r p*|p.1|^((1-c^2)*(3+2*c^2)/2)) ∧
      |Real.log (Ω p/partialV (regionK (c^2) K uIn) r p)-Real.log (gamma c p)| ≤
        (1/2)*|p.1|^((2-c^2*(c^2+1))/2) ∧
      |partialV (regionK (c^2) K uIn) r p-1/2| ≤ (1/2)*|p.1|^((2-c^2*(c^2+1))/2) := by
  let R := regionK (c^2) K uIn
  have H := riaBc_global_bounds hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hrad := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  intro p hp
  have hu : p.1 < 0 := hp.2.1
  have hw : 0 < |p.1|^((2-c^2*(c^2+1))/2) := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have h2 := (H p hp).1 1
  have h3 := (H p hp).1 2
  change |Real.log (Ω p/max (partialV R r p) (1/8))-Real.log (gamma c p)|/_ ≤ 1/2 at h2
  rw [max_eq_left (by linarith [(hrad p hp).1])] at h2
  have ha2 := (div_le_iff₀ hw).mp h2
  have ha3 := (div_le_iff₀ hw).mp h3
  refine ⟨?_,ha2,ha3⟩
  by_cases he : p.1 = p.2
  · have hr0 : r p = 0 := (hdata.1 p hp).2.mpr he
    simp [energy,he,hr0]
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp.2.2.1 he
    have htri := riaEs_region_triangle (sq_nonneg c) hK hp
    have hc0 : r (p.1,p.1) = 0 :=
      (hdata.1 (p.1,p.1) (htri ⟨le_rfl,le_rfl,hlt.le⟩)).2.mpr rfl
    have hnorm := riaBc_functionals_eq (c := c) (Ω := Ω) (φ := φ) hs.2.1
      (hs.2.2.2.1.of_le (by norm_num)) hlt htri hc0 (fun q hq => (hrad q (htri hq)).1)
    have h1 := (H p hp).1 0
    rw [hnorm.1] at h1
    exact (div_le_iff₀ (mul_pos (hpos p hp hlt)
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))).mp h1

/-- Graph node RIA-BC, strong global gamma estimate: the exact C_gamma estimate holds on all Region I,
with within-domain derivatives and the same preselected constants. -/
theorem riaBc_global_gamma {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ∀ p ∈ regionK (c^2) K uIn,
      |Real.log (Ω p/partialV (regionK (c^2) K uIn) r p)-Real.log (gamma c p)| ≤
        gammaConstant Λ (c^2) K*|p.1|^(2-c^2*(c^2+1)) := by
  let R := regionK (c^2) K uIn
  have H := riaBc_global_bounds hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hrad := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hR0 : R ⊆ D0 := by
    intro p hp
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hC0 : 0 ≤ radiusConstant Λ (c^2) := by unfold radiusConstant; positivity
  intro p hp
  have hu : p.1 < 0 := hp.2.1
  by_cases he : p.1 = p.2
  · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    have hc0 := hcentre p.1 (by rw [← ep]; exact hp)
    have hG := (GarfProv.explicit_center c).2 (p.1,p.1) (by rw [← ep]; exact hR0 hp) rfl
    have hγ : gamma c (p.1,p.1) = 2 := by unfold gamma; rw [hG.2.2.2.2.1]; norm_num
    rw [ep,hc0.2.1,hc0.2.2.1,hγ]
    norm_num
    exact mul_nonneg (riaBc_constants_positive hK).2.2.le (Real.rpow_nonneg (abs_nonneg _) _)
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp.2.2.1 he
    have hv : p.2 < 0 := (hR0 hp).2
    let T := centreTriangle p.1 p.2
    have hT : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle hlt
    have hTR : T ⊆ R := riaEs_region_triangle (sq_nonneg c) hK hp
    have hsT := Model2.isDoubleNullSolution_mono hs hTR hT
    have hdT := hasCenterData_restrict hs hdata hTR hT
    have eV (q : ℝ × ℝ) (hq : q ∈ T) : partialV T r q = partialV R r q :=
      Model2.partialV_subset hTR hT hq (hs.2.2.2.1.differentiableOn (by norm_num) _ (hTR hq))
    have hE : energy T (fun q => φ q-phi c q) p ≤
        energyConstant Λ (c^2) K*(r p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) := by
      rw [riaBc_energy_restrict
        ((hs.2.2.2.2.1.of_le (by norm_num)).sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hR0)) hlt hTR]
      exact (H p hp).2.1
    have hU : |p.1| ≤ |uIn| := by rw [abs_of_neg hu,abs_of_neg huIn]; linarith only [hp.1]
    have hbound : K*|p.1|^(c^2+2) ≤ |p.2| := by rw [abs_of_neg hv]; linarith only [hp.2.2.2]
    have hh := riaBc_gamma_triangle hΛ hc hc1 hK hlt hv hsT hdT (hU.trans hcut) hbound
      (fun q hq => by rw [eV q hq]; exact (hrad q (hTR hq)).1)
      (fun q hq => (hrad q (hTR hq)).2.2.2.2.2.1)
      (fun q hq => by rw [eV q hq]; exact (hrad q (hTR hq)).2.2.2.2.2.2.1)
      (fun q hq => (hrad q (hTR hq)).2.2.2.2.2.2.2.2.trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (min_le_left ((r q)^3*(|q.1|/|q.2|)^(c^2)) ((r q)^2*|q.1|)) hC0)) hE
    rw [eV p ⟨le_rfl,hlt.le,le_rfl⟩] at hh
    exact hh

end CriticalCollapse.Riabc272
