module

public import CriticalCollapse.Proofs.Rij276.RadiusIntegrals
public import CriticalCollapse.Proofs.Rij276.LapseIntegrals
public import CriticalCollapse.Proofs.Rij276.WeightedWave

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 GarfExact DoubleNull CentreExt

/-- Graph node RR-63A-C1, centre clauses (RR-63A-CLOSE L194;
clauses 6.1–6.8): the scalar and forcing errors, first weighted and
scalar error derivatives, first lapse errors and lapse derivatives, and
second pure radius derivatives have their exact zero values on Gamma.
All statements use derivatives within the original Region I domain. -/
theorem rr63aC1_centreValues {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2)
    (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t) :
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ∀ t ∈ Ico uIn 0,
      f (t,t) = 0 ∧ scalarForcing D r c (t,t) = 0 ∧
      partialU D (weightedScalar r φ c) (t,t) = 0 ∧ partialV D (weightedScalar r φ c) (t,t) = 0 ∧
      partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialU D (logLapseError Ω c) (t,t) = 0 ∧ partialV D (logLapseError Ω c) (t,t) = 0 ∧
      partialU D Ω (t,t) = 0 ∧ partialV D Ω (t,t) = 0 ∧
      partialU D (partialU D r) (t,t) = 0 ∧ partialV D (partialV D r) (t,t) = 0 := by
  intro D f
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hD0 := regionK_subset_D0 (d := c^2) (uIn := uIn) hK
  have hdata := riaBc_global_centerData hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hG0 := garfExact_solution c 2 le_rfl
  have hG := Model2.isDoubleNullSolution_mono hG0 hD0 hs.2.1
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub hG.2.2.2.2.1
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hlogG : ContDiffOn ℝ 2 (fun q => Real.log (lapse c q)) D :=
    hG.2.2.1.log (fun q hq => (hG.2.2.2.2.2.1 q hq).ne')
  intro t ht
  have htD : (t,t) ∈ D := Riasm275.riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
  have hcD := hdata.2 (t,t) htD rfl
  obtain ⟨_,_,_,hgφ,_,_,hg0,_,hgu,hgv⟩ := garfExact_centre c t ht.2
  have hf0 : f (t,t) = 0 := by
    change φ (t,t)-phi c (t,t) = 0
    rw [hcD.2.1,hgφ]
    simp only [phiCenterLog,sub_self]
  obtain ⟨a,b,hab,htT,hT⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 (t,t) htD
  have hcen := LocRi191.riaIe_source_centre hab hs hdata hD0 hT t ⟨htT.1,htT.2.2⟩
  have hF : scalarForcing D r c (t,t) = 0 := by
    unfold scalarForcing
    rw [hcen.2.2.1,hcD.1]
    simp only [radius,sub_self,zero_div,mul_zero,div_zero,zero_add]
    ring
  have hw := sqrtProduct_hasFDerivWithinAt_zero (hs.2.2.2.1.continuousOn _ htD)
    (hf.differentiableOn (by norm_num) _ htD) (hcentre t htD).1 hf0
  have hwu : partialU D (weightedScalar r φ c) (t,t) = 0 := by
    rw [show partialU D (weightedScalar r φ c) (t,t) = _ from partialU_eq_of_hasFDerivWithinAt hw (hs.2.1 _ htD)]
    simp
  have hwv : partialV D (weightedScalar r φ c) (t,t) = 0 := by
    rw [show partialV D (weightedScalar r φ c) (t,t) = _ from partialV_eq_of_hasFDerivWithinAt hw (hs.2.1 _ htD)]
    simp
  have eU := Model2.partialU_subset hD0 hs.2.1 htD
    (hG0.2.2.1.differentiableOn (by norm_num) (t,t) (hD0 htD))
  have eV := Model2.partialV_subset hD0 hs.2.1 htD
    (hG0.2.2.1.differentiableOn (by norm_num) (t,t) (hD0 htD))
  have du := hs.2.2.1.differentiableOn (by norm_num) (t,t) htD
  have dg := hG.2.2.1.differentiableOn (by norm_num) (t,t) htD
  have hlu : partialU D (logLapseError Ω c) (t,t) = 0 := by
    rw [show partialU D (logLapseError Ω c) (t,t) = _ from
      partialU_sub (hs.2.1 _ htD) (hlog.differentiableOn (by norm_num) _ htD)
        (hlogG.differentiableOn (by norm_num) _ htD),
      GT03.partialU_log (hs.2.1 _ htD) du (hs.2.2.2.2.2.1 _ htD).ne',
      GT03.partialU_log (hs.2.1 _ htD) dg (hG.2.2.2.2.2.1 _ htD).ne',
      hcD.2.2.2.2.1,hcD.2.2.2.2.2.1,eU,hg0,hgu]
    norm_num
  have hlv : partialV D (logLapseError Ω c) (t,t) = 0 := by
    rw [show partialV D (logLapseError Ω c) (t,t) = _ from
      partialV_sub (hs.2.1 _ htD) (hlog.differentiableOn (by norm_num) _ htD)
        (hlogG.differentiableOn (by norm_num) _ htD),
      GT03.partialV_log (hs.2.1 _ htD) du (hs.2.2.2.2.2.1 _ htD).ne',
      GT03.partialV_log (hs.2.1 _ htD) dg (hG.2.2.2.2.2.1 _ htD).ne',
      hcD.2.2.2.2.1,hcD.2.2.2.2.2.2,eV,hg0,hgv]
    norm_num
  have hrr := rr63aC1_radiusSecond_centre hΛ hc hc1 hK huIn hcut hs hcentre t ht
  exact ⟨hf0,hF,hwu,hwv,hcen.2.2.2.1,hcen.2.2.2.2,hlu,hlv,
    hcD.2.2.2.2.2.1,hcD.2.2.2.2.2.2,hrr.2,hrr.1⟩

end CriticalCollapse.Rij276
