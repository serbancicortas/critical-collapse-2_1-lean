module

public import CriticalCollapse.Proofs.GarfEight.Weights
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.1): the explicit Garfinkle
second-u and uuv scalar jets have the two weights needed for D-MISS.
The coefficient is |c|, so both signs of the centre parameter are covered. -/
theorem garfinkle_highU_bounds (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    |partialU D0 (partialU D0 (GarfExact.phi c)) p| ≤
      |c| *(|p.1|^(-(3 : ℝ)/2)*|p.2|^(-(1 : ℝ)/2)) ∧
    |partialU D0 (partialU D0 (partialV D0 (GarfExact.phi c))) p| ≤
      |c| *(|p.1|^(-(3 : ℝ)/2)*|p.2|^(-(3 : ℝ)/2)) := by
  obtain ⟨ha,hb,_hau,_hbv⟩ := garfExact_roots hp
  have hu : p.1 ≤ 0 := hp.1.trans hp.2.le
  have hjet := garfExact_scalar_jets c hp
  have hu3 := GarfEight.garfEight_halfPower p.1 hu 3
  have hv1 := GarfEight.garfEight_halfPower p.2 hp.2.le 1
  have hv3 := GarfEight.garfEight_halfPower p.2 hp.2.le 3
  norm_num only [Nat.cast_ofNat] at hu3 hv1 hv3
  rw [hjet.1,hjet.2.2.1]
  norm_num only at hu3 hv1 hv3 ⊢
  rw [hu3,hv1,hv3]
  change |phiUU c p| ≤ |c| *(((a p)^(3 : ℕ))⁻¹*((b p)^(1 : ℕ))⁻¹) ∧
    |phiUUV c p| ≤ |c| *(((a p)^(3 : ℕ))⁻¹*((b p)^(3 : ℕ))⁻¹)
  have hbase1 : b p*(2*a p+b p) ≤ 2*(a p+b p)^(2 : ℕ) := by
    nlinarith only [sq_nonneg (a p),sq_nonneg (b p),mul_nonneg ha.le hb.le]
  have hbase2 : (b p)^(2 : ℕ)*(3*a p+b p) ≤ 4*(a p+b p)^(3 : ℕ) := by
    have hn : 0 ≤ 4*(a p)^(3 : ℕ)+12*(a p)^(2 : ℕ)*b p+
        9*a p*(b p)^(2 : ℕ)+3*(b p)^(3 : ℕ) := by positivity
    nlinarith only [hn]
  constructor
  · dsimp only [phiUU]
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*a p+b p),
      abs_of_pos (by positivity : 0 < 2*(a p)^(3 : ℕ)*(a p+b p)^(2 : ℕ))]
    calc
      _ ≤ |c|/((a p)^(3 : ℕ)*b p) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        convert mul_le_mul_of_nonneg_left hbase1
          (show 0 ≤ |c| *(a p)^(3 : ℕ) by positivity) using 1 <;> ring
      _ = _ := by simp only [pow_one]; ring
  · dsimp only [phiUUV]
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 3*a p+b p),
      abs_of_pos (by positivity : 0 < 4*(a p)^(3 : ℕ)*b p*(a p+b p)^(3 : ℕ))]
    calc
      _ ≤ |c|/((a p)^(3 : ℕ)*(b p)^(3 : ℕ)) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        convert mul_le_mul_of_nonneg_left hbase2
          (show 0 ≤ |c| *(a p)^(3 : ℕ)*b p by positivity) using 1 <;> ring
      _ = _ := by ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.1): the explicit Garfinkle
jets restrict to the enlarged background domain using within-domain
operators. No ambient-derivative interpretation is needed. -/
theorem garfinkle_highU_restrict {D : Set (ℝ × ℝ)}
    (hsub : D ⊆ D0) (hD : UniqueDiffOn ℝ D) (c : ℝ) :
    EqOn (partialU D (partialU D (GarfExact.phi c)))
      (partialU D0 (partialU D0 (GarfExact.phi c))) D ∧
    EqOn (partialU D (partialU D (partialV D (GarfExact.phi c))))
      (partialU D0 (partialU D0 (partialV D0 (GarfExact.phi c)))) D := by
  have hf : ContDiffOn ℝ 3 (GarfExact.phi c) D0 :=
    (garfExact_smooth c).2.of_le (by simp)
  have hfu : ContDiffOn ℝ 2 (partialU D0 (GarfExact.phi c)) D0 :=
    contDiffOn_partialU (n := 2) hf garfExact_uniqueDiff
  have hfv : ContDiffOn ℝ 2 (partialV D0 (GarfExact.phi c)) D0 :=
    contDiffOn_partialV (n := 2) hf garfExact_uniqueDiff
  have hfuv : ContDiffOn ℝ 1 (partialU D0 (partialV D0 (GarfExact.phi c))) D0 :=
    contDiffOn_partialU (n := 1) hfv garfExact_uniqueDiff
  have eu : EqOn (partialU D (GarfExact.phi c)) (partialU D0 (GarfExact.phi c)) D := by
    intro p hp
    exact Model2.partialU_subset hsub hD hp ((hf.differentiableOn (by norm_num)) p (hsub hp))
  have ev : EqOn (partialV D (GarfExact.phi c)) (partialV D0 (GarfExact.phi c)) D := by
    intro p hp
    exact Model2.partialV_subset hsub hD hp ((hf.differentiableOn (by norm_num)) p (hsub hp))
  have euv : EqOn (partialU D (partialV D (GarfExact.phi c)))
      (partialU D0 (partialV D0 (GarfExact.phi c))) D := by
    intro p hp
    rw [partialU_congr ev hp]
    exact Model2.partialU_subset hsub hD hp ((hfv.differentiableOn (by norm_num)) p (hsub hp))
  constructor
  · intro p hp
    rw [partialU_congr eu hp]
    exact Model2.partialU_subset hsub hD hp ((hfu.differentiableOn (by norm_num)) p (hsub hp))
  · intro p hp
    rw [partialU_congr euv hp]
    exact Model2.partialU_subset hsub hD hp ((hfuv.differentiableOn (by norm_num)) p (hsub hp))

end CriticalCollapse.RiEps
