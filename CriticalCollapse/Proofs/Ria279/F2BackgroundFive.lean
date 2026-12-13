module

public import CriticalCollapse.Proofs.Ria279.LapseRestriction
public import CriticalCollapse.Proofs.Ria279.C2BackgroundWeights

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Rij276

/-- Graph node RIB-F2, G-B5/G-B6 weight conversion (RI-GAPS-B L234–251). -/
theorem ribF2_backgroundWeights {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    let G := (U*V)^(-(1:ℝ)/2)
    U^(-(3:ℝ)/2)*V^(-(3:ℝ)/2) = G/(U*V) ∧
      U^(-(1:ℝ)/2)*V^(-(5:ℝ)/2) = G/V^2 := by
  intro G
  have hG : G = U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2) := Real.mul_rpow hU.le hV.le
  have eU : U^(-(3:ℝ)/2) = U^(-(1:ℝ)/2)/U := by
    calc
      _ = U^(-(1:ℝ)/2-1) := by congr 1; norm_num
      _ = U^(-(1:ℝ)/2)/U^(1:ℝ) := Real.rpow_sub hU _ _
      _ = _ := by rw [Real.rpow_one]
  have eV : V^(-(3:ℝ)/2) = V^(-(1:ℝ)/2)/V := by
    calc
      _ = V^(-(1:ℝ)/2-1) := by congr 1; norm_num
      _ = V^(-(1:ℝ)/2)/V^(1:ℝ) := Real.rpow_sub hV _ _
      _ = _ := by rw [Real.rpow_one]
  have eV2 : V^(-(5:ℝ)/2) = V^(-(1:ℝ)/2)/V^2 := by
    calc
      _ = V^(-(1:ℝ)/2-2) := by congr 1; norm_num
      _ = V^(-(1:ℝ)/2)/V^(2:ℝ) := Real.rpow_sub hV _ _
      _ = _ := by rw [Real.rpow_two]
  constructor
  · rw [eU,eV,hG]; ring
  · rw [eV2,hG]; ring


/-- Graph node RIB-F2, all six background derivative bounds in (2.4.1)
(RI-GAPS-B L234–251), restricted to the source domain and kept in the
source order of the mixed third derivative. -/
theorem ribF2_backgroundJets {D : Set (ℝ × ℝ)} {c : ℝ}
    (hD : UniqueDiffOn ℝ D) (hD0 : D ⊆ D0)
    (hcl : ∀ q ∈ D, q ∈ closure (interior D)) (hcabs : |c| ≤ 1)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let U := |p.1|
    let V := |p.2|
    let G := (U*V)^(-(1:ℝ)/2)
    let gU := partialU D0 (phi c)
    let gV := partialV D0 (phi c)
    |gU p| ≤ 1/U ∧ |gV p| ≤ G ∧
    |partialV D gU p| ≤ G/U ∧ |partialV D gV p| ≤ G/V ∧
    |partialV D (partialV D gU) p| ≤ G/(U*V) ∧
    |partialV D (partialV D gV) p| ≤ G/V^2 := by
  intro U V G gU gV
  have hp0 := hD0 hp
  have hu : p.1 < 0 := hp0.1.trans_lt hp0.2
  have hU : 0 < U := abs_pos.mpr hu.ne
  have hV : 0 < V := abs_pos.mpr hp0.2.ne
  have hVU : V ≤ U := by dsimp only [U,V]; rw [abs_of_neg hu,abs_of_neg hp0.2]; linarith only [hp0.1]
  have hg3 : ContDiffOn ℝ 3 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := hg3.of_le (by norm_num)
  have hGD := (garfExact_solution c 2 le_rfl).2.1
  have hgD := hg3.mono hD0
  have hU2 := contDiffOn_partialU (n := 2) hg3 hGD
  have hV2 := contDiffOn_partialV (n := 2) hg3 hGD
  have bg := GarfEight.garfEight_sourceBounds c hcabs hp0
  have bw := c2phiMain_backgroundWeights (d := 1) hV hVU (by norm_num)
  have bw2 := ribF2_backgroundWeights hU hV
  have hcl0 : p ∈ closure (interior D0) :=
    (closure_mono (interior_mono hD0)) (hcl p hp)
  have eU := Model2.partialV_subset hD0 hD hp (hU2.differentiableOn (by norm_num) p hp0)
  have eV := Model2.partialV_subset hD0 hD hp (hV2.differentiableOn (by norm_num) p hp0)
  have egU : EqOn gU (partialU D (phi c)) D := by
    intro q hq
    exact (Model2.partialU_subset hD0 hD hq (hg3.differentiableOn (by norm_num) q (hD0 hq))).symm
  have eUV : EqOn (partialV D gU) (partialU D (partialV D (phi c))) D := by
    intro q hq
    rw [partialV_congr egU hq,← partialU_partialV_comm (hgD.of_le (by norm_num)) hD hq (hcl q hq)]
  have eVV : EqOn (partialV D (partialV D (phi c))) (partialV D0 (partialV D0 (phi c))) D :=
    fun q hq => ribLapse2_second_restrict hD0 hD hGD hg2 hq
  have euvv : partialV D (partialV D gU) p = partialU D0 (partialV D0 (partialV D0 (phi c))) p := by
    rw [partialV_congr eUV hp,← partialU_partialV_comm
      (contDiffOn_partialV (n := 2) hgD hD) hD hp (hcl p hp),partialU_congr eVV hp]
    exact Model2.partialU_subset hD0 hD hp
      ((contDiffOn_partialV (n := 1) hV2 hGD).differentiableOn (by norm_num) p hp0)
  have evvv := ribLapse2_second_restrict hD0 hD hGD hV2 hp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [Real.rpow_neg_one,one_div] using bg.1
  · simpa only [abs_mul] using bg.2.1
  · rw [eU,← partialU_partialV_comm hg2 hGD hp0 hcl0,← bw.2.2.1]
    exact bg.2.2.1
  · rw [eV,← bw.2.2.2]
    exact bg.2.2.2.1
  · rw [euvv,← bw2.1]
    have hh := bg.2.2.2.2.1
    rw [abs_mul,Real.mul_rpow (abs_nonneg p.1) (abs_nonneg p.2)] at hh
    exact hh
  · rw [evvv,← bw2.2]
    exact bg.2.2.2.2.2.1

end CriticalCollapse.Ria279
