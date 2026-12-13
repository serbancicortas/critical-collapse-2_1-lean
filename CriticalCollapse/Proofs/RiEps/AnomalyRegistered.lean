module

public import CriticalCollapse.Proofs.RiEps.AnomalyEstimates

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull Riabc272 Ri211 GarfExact Rij276

/-- Graph node RIE-A3 (RIEPS-CLOSE L108–117): restriction preserves
all four radius jets and hence the third logarithmic jet. Only the
radius derivative at the evaluation point must be nonzero. -/
theorem logRadiusThird_restrict_local {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r D) {p : ℝ × ℝ} (hp : p ∈ Q)
    (hne : partialV Q r p ≠ 0) :
    partialV Q (partialV Q (partialV Q (fun q => Real.log (partialV Q r q)))) p =
      partialV D (partialV D (partialV D (fun q => Real.log (partialV D r q)))) p := by
  have hr1 : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hr hD
  have hr2 : ContDiffOn ℝ 2 (partialV D (partialV D r)) D := contDiffOn_partialV hr1 hD
  have hr3 : ContDiffOn ℝ 1 (partialV D (partialV D (partialV D r))) D :=
    contDiffOn_partialV hr2 hD
  have e1 : EqOn (partialV Q r) (partialV D r) Q := fun q hq =>
    Model2.partialV_subset hQD hQ hq (hr.differentiableOn (by norm_num) q (hQD hq))
  have e2 : EqOn (partialV Q (partialV Q r)) (partialV D (partialV D r)) Q := by
    intro q hq
    rw [partialV_congr e1 hq]
    exact Model2.partialV_subset hQD hQ hq (hr1.differentiableOn (by norm_num) q (hQD hq))
  have e3 : EqOn (partialV Q (partialV Q (partialV Q r)))
      (partialV D (partialV D (partialV D r))) Q := by
    intro q hq
    rw [partialV_congr e2 hq]
    exact Model2.partialV_subset hQD hQ hq (hr2.differentiableOn (by norm_num) q (hQD hq))
  have e4 : EqOn (partialV Q (partialV Q (partialV Q (partialV Q r))))
      (partialV D (partialV D (partialV D (partialV D r)))) Q := by
    intro q hq
    rw [partialV_congr e3 hq]
    exact Model2.partialV_subset hQD hQ hq (hr3.differentiableOn (by norm_num) q (hQD hq))
  have hneD : partialV D r p ≠ 0 := by rwa [e1 hp] at hne
  rw [partialV_log_third_local hQ (contDiffOn_partialV (hr.mono hQD) hQ) hp hne,
    partialV_log_third_local hD hr1 (hQD hp) hneD, e1 hp, e2 hp, e3 hp, e4 hp]

/-- Graph node RIE-A3 (RIEPS-CLOSE L106–117): actual landed
background estimates fix the constant before the cone. A tail restriction
uses only finite C4 radius typing and the primitive C2 solution and centre
data; no global positivity or smoothness package is an extra premise. -/
theorem rieA3_registered_tail (Lambda : ℝ) (hLambda : Lambda < 0) (c : ℝ)
    (hc0 : 3 / 4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ U > 0, ∃ C > 0, ∀ uIn < (0 : ℝ), ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Lambda (regionI c Lambda uIn) O r phi →
      HasCenterData (regionI c Lambda uIn) (phiCenterLog c) O r phi →
      ContDiffOn ℝ 4 r (regionI c Lambda uIn) →
      ∀ a ∈ Ico uIn 0, -U ≤ a → ∀ eps ∈ Icc (0 : ℝ) 1,
      ∀ v, (a,v) ∈ regionI c Lambda uIn →
      let D := regionI c Lambda uIn
      eps*(2-eps)*|partialV D (partialV D (partialV D (fun q => Real.log (partialV D r q)))) (a,v)| ≤
        C*eps*|a|^(c^2+2)*|v|^(-c^2-3) ∧
      eps*(2-eps)*|partialV D (partialV D (partialV D (fun q => Real.log (partialV D r q)))) (a,v)| ≤
        C*eps*|v|^(-3 : ℝ) := by
  obtain ⟨U,hU,C,hC,H⟩ := rieA3 Lambda hLambda c hc0 hc1
  let K := (4 : ℝ)^zC c*|Lambda|^(1/c^2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  let UB := bootstrapThreshold Lambda (c^2) K
  have hUB : 0 < UB := riaBc_threshold_positive hLambda hc0 hc1 hK
  refine ⟨min U UB,lt_min hU hUB,C,hC,?_⟩
  intro uIn huIn O r phi hs hd hr a ha hacut eps heps v hv
  let D := regionI c Lambda uIn
  let Q := regionI c Lambda a
  have haU : a ∈ Ico (-U) 0 := ⟨by linarith [min_le_left U UB],ha.2⟩
  have hab : |a| ≤ UB := by rw [abs_of_neg ha.2]; linarith [min_le_right U UB]
  have hQD : Q ⊆ D := fun p hp => ⟨ha.1.trans hp.1,hp.2⟩
  have hQ : UniqueDiffOn ℝ Q := by
    rw [show Q = regionK (c^2) K a from Ria279.regionI_eq_regionK (by linarith)]
    exact riaBc_region_uniqueDiff (sq_nonneg c) hK ha.2
      (riaBc_threshold_p1 hLambda hc0 hc1 hK ha.2 hab)
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hdQ := R1fu287.hasCenterData_mono hs hd hQD hQ
  have hvQ : (a,v) ∈ Q := ⟨le_rfl,ha.2,hv.2.2⟩
  have hb := H a haU O r phi hsQ hdQ eps heps (a,v) hvQ
  obtain ⟨_hall,hgeo⟩ := Ria279.mainPropositionRegionI_geometry7 hLambda hc0 hc1 ha.2 hab hsQ hdQ
  have hpne : partialV Q r (a,v) ≠ 0 := by
    have hh := (hgeo (a,v) hvQ).2.1
    have hpK : (a,v) ∈ regionK (c^2) K a := by
      rwa [← Ria279.regionI_eq_regionK (by linarith : 0 < c^2)]
    have hgpos : 0 < garfinkleGamma c (a,v) := by
      rw [LocexRi184.garfinkleGamma_eq c (regionK_subset_D0 hK hpK)]
      exact mul_pos (by norm_num) (garfExact_lapse_pos c (a,v)).1
    intro he
    have hz : |O (a,v)/partialV Q r (a,v)| = 0 := by rw [he]; simp
    change (Real.exp 1)⁻¹*|garfinkleGamma c (a,v)| ≤ |O (a,v)/partialV Q r (a,v)| at hh
    rw [hz] at hh
    have hpos : 0 < (Real.exp 1)⁻¹*|garfinkleGamma c (a,v)| := by positivity
    linarith only [hh,hpos]
  have heq := logRadiusThird_restrict_local hQD hs.2.1 hQ hr hvQ hpne
  dsimp only [D,Q] at heq
  dsimp only at hb ⊢
  rwa [heq] at hb

end CriticalCollapse.RiEps
