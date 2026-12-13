module

public import CriticalCollapse.Proofs.RiEps.GarfHigherU

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- RIEOPEN-CLOSE §4.1: the two D-MISS weights equal the corresponding
half-integer product weights on the negative quadrant. -/
theorem higherU_weight_identities {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    U^(-2 : ℝ)*(U/V)^(1/2 : ℝ) = U^(-(3 : ℝ)/2)*V^(-(1 : ℝ)/2) ∧
    U^(-2 : ℝ)*V^(-1 : ℝ)*(U/V)^(1/2 : ℝ) = U^(-(3 : ℝ)/2)*V^(-(3 : ℝ)/2) := by
  have hfirst : U^(-2 : ℝ)*(U/V)^(1/2 : ℝ) = U^(-(3 : ℝ)/2)*V^(-(1 : ℝ)/2) := by
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv,← Real.rpow_neg hV.le (1/2 : ℝ)]
    calc
      _ = (U^(-2 : ℝ)*U^(1/2 : ℝ))*V^(-(1 : ℝ)/2) := by ring
      _ = _ := by rw [← Real.rpow_add hU]; norm_num
  refine ⟨hfirst,?_⟩
  calc
    _ = (U^(-2 : ℝ)*(U/V)^(1/2 : ℝ))*V^(-1 : ℝ) := by ring
    _ = (U^(-(3 : ℝ)/2)*V^(-(1 : ℝ)/2))*V^(-1 : ℝ) := by rw [hfirst]
    _ = U^(-(3 : ℝ)/2)*(V^(-(1 : ℝ)/2)*V^(-1 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hV]; norm_num

/-- RIEOPEN-CLOSE §4.1: high-u within-domain derivatives are linear
on the two finite-C3 fields used in the background subtraction. -/
theorem partialU_highOrder_sub {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (fun q => f q-g q)) p =
      partialU D (partialU D f) p-partialU D (partialU D g) p ∧
    partialU D (partialU D (partialV D (fun q => f q-g q))) p =
      partialU D (partialU D (partialV D f)) p-partialU D (partialU D (partialV D g)) p := by
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by norm_num)
  have hg2 : ContDiffOn ℝ 2 g D := hg.of_le (by norm_num)
  have eu : EqOn (partialU D (fun q => f q-g q))
      (fun q => partialU D f q-partialU D g q) D := by
    intro q hq
    exact partialU_sub (hD q hq) ((hf.differentiableOn (by norm_num)) q hq)
      ((hg.differentiableOn (by norm_num)) q hq)
  have ev : EqOn (partialV D (fun q => f q-g q))
      (fun q => partialV D f q-partialV D g q) D := by
    intro q hq
    exact partialV_sub (hD q hq) ((hf.differentiableOn (by norm_num)) q hq)
      ((hg.differentiableOn (by norm_num)) q hq)
  have euv : EqOn (partialU D (partialV D (fun q => f q-g q)))
      (fun q => partialU D (partialV D f) q-partialU D (partialV D g) q) D := by
    intro q hq
    rw [partialU_congr ev hq,
      partialU_sub (hD q hq) (differentiableWithinAt_partialV hf2 hD hq)
        (differentiableWithinAt_partialV hg2 hD hq)]
  constructor
  · rw [partialU_congr eu hp,
      partialU_sub (hD p hp) (differentiableWithinAt_partialU hf2 hD hp)
        (differentiableWithinAt_partialU hg2 hD hp)]
  · have hfv : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV (n := 2) hf hD
    have hgv : ContDiffOn ℝ 2 (partialV D g) D := contDiffOn_partialV (n := 2) hg hD
    rw [partialU_congr euv hp,
      partialU_sub (hD p hp) (differentiableWithinAt_partialU hfv hD hp)
        (differentiableWithinAt_partialU hgv hD hp)]

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.1, D-MISS): the two background
subtraction bounds follow from the U3/U4 predecessor rows and the proved
explicit Garfinkle jets on the enlarged background domain. This auxiliary
proves the D-MISS subclauses only, not the epsilon difference clauses. -/
theorem backgroundDifference_highU_bound {D : Set (ℝ × ℝ)}
    (hsub : D ⊆ GarfExact.D0) (hD : UniqueDiffOn ℝ D)
    {phi : ℝ × ℝ → ℝ} (hphi : ContDiffOn ℝ 3 phi D)
    {c C : ℝ} (hc : |c| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ D)
    (hUU : |partialU D (partialU D phi) p| ≤ C*|p.1|^(-2 : ℝ)*|p.1/p.2|^(1/2 : ℝ))
    (hUUV : |partialU D (partialU D (partialV D phi)) p| ≤
      C*|p.1|^(-2 : ℝ)*|p.2|^(-1 : ℝ)*|p.1/p.2|^(1/2 : ℝ)) :
    |partialU D (partialU D (fun q => phi q-GarfExact.phi c q)) p| ≤
      (C+1)*|p.1|^(-2 : ℝ)*|p.1/p.2|^(1/2 : ℝ) ∧
    |partialU D (partialU D (partialV D (fun q => phi q-GarfExact.phi c q))) p| ≤
      (C+1)*|p.1|^(-2 : ℝ)*|p.2|^(-1 : ℝ)*|p.1/p.2|^(1/2 : ℝ) := by
  have hp0 := hsub hp
  have hu : 0 < |p.1| := abs_pos.mpr (lt_of_le_of_lt hp0.1 hp0.2).ne
  have hv : 0 < |p.2| := abs_pos.mpr hp0.2.ne
  have hweights := higherU_weight_identities hu hv
  rw [← abs_div] at hweights
  have hg0 := garfinkle_highU_bounds c hp0
  have hres := garfinkle_highU_restrict hsub hD c
  have hg1 : |partialU D (partialU D (GarfExact.phi c)) p| ≤
      |p.1|^(-2 : ℝ)*|p.1/p.2|^(1/2 : ℝ) := by
    rw [hres.1 hp,hweights.1]
    exact hg0.1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (by positivity))
  have hg2 : |partialU D (partialU D (partialV D (GarfExact.phi c))) p| ≤
      |p.1|^(-2 : ℝ)*|p.2|^(-1 : ℝ)*|p.1/p.2|^(1/2 : ℝ) := by
    rw [hres.2 hp,hweights.2]
    exact hg0.2.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (by positivity))
  have hg3 : ContDiffOn ℝ 3 (GarfExact.phi c) D :=
    ((GarfExact.garfExact_smooth c).2.of_le (by simp)).mono hsub
  obtain ⟨e1,e2⟩ := partialU_highOrder_sub hD hphi hg3 hp
  rw [e1,e2]
  constructor
  · calc
      _ ≤ |partialU D (partialU D phi) p|+|partialU D (partialU D (GarfExact.phi c)) p| := abs_sub _ _
      _ ≤ C*|p.1|^(-2 : ℝ)*|p.1/p.2|^(1/2 : ℝ)+|p.1|^(-2 : ℝ)*|p.1/p.2|^(1/2 : ℝ) := add_le_add hUU hg1
      _ = _ := by ring
  · calc
      _ ≤ |partialU D (partialU D (partialV D phi)) p|+
        |partialU D (partialU D (partialV D (GarfExact.phi c))) p| := abs_sub _ _
      _ ≤ C*|p.1|^(-2 : ℝ)*|p.2|^(-1 : ℝ)*|p.1/p.2|^(1/2 : ℝ)+
        |p.1|^(-2 : ℝ)*|p.2|^(-1 : ℝ)*|p.1/p.2|^(1/2 : ℝ) := add_le_add hUUV hg2
      _ = _ := by ring

end CriticalCollapse.RiEps
