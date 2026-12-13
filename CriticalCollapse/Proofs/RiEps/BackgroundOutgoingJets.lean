module

public import CriticalCollapse.Proofs.RiEps.BackgroundSecondURegistered

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact

/-- Graph node RIE-DU (RIEOPEN-CLOSE §§3.4,4.1): the three lower
scalar jets needed in the differentiated centre transport follow from
the displayed background remainder rows and explicit Garfinkle jets.
This analytic helper keeps the two radius gains explicit. -/
theorem background_scalar_outgoingJets
    {D : Set (ℝ × ℝ)} {phi : ℝ × ℝ → ℝ} {c B M s r : ℝ}
    (hD : UniqueDiffOn ℝ D) (hsub : D ⊆ D0)
    (hf : ContDiffOn ℝ 3 phi D) (hc : |c| ≤ 1)
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hscale : r*|p.1| *|p.1/p.2|^s ≤ M)
    (hscale2 : |p.1|^2*|p.1/p.2|^s ≤ M)
    (hUV : |partialU D (partialV D (fun q => phi q-GarfExact.phi c q)) p| ≤
      B*r*(|p.1|^(s-1/2)*|p.2|^(-s-1/2)))
    (hVV : |partialV D (partialV D (fun q => phi q-GarfExact.phi c q)) p| ≤
      B*r*|p.1|^s*|p.2|^(-s-1))
    (hUVV : |partialU D (partialV D (partialV D (fun q => phi q-GarfExact.phi c q))) p| ≤
      B*|p.1|^s*|p.2|^(-s-1)) :
    |partialU D (partialV D phi) p| ≤
      (B*M+1)/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) ∧
    |partialV D (partialV D phi) p| ≤
      (B*M+1)/|p.1|^2*|p.1/p.2|^(3/2 : ℝ) ∧
    |partialU D (partialV D (partialV D phi)) p| ≤
      (B*M+1)/|p.1|^3*|p.1/p.2|^(3/2 : ℝ) := by
  have hp0 := hsub hp
  have hU : 0 < |p.1| := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hV : 0 < |p.2| := abs_pos.mpr hp0.2.ne
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div]
    apply (one_le_div hV).2
    rw [abs_of_neg (hp0.1.trans_lt hp0.2),abs_of_neg hp0.2]
    exact neg_le_neg hp0.1
  have hx : 0 < |p.1/p.2| := lt_of_lt_of_le (by norm_num) hX
  have hXX : |p.1/p.2| ≤ |p.1/p.2|^(3/2 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1:ℝ) ≤ 3/2)
  have hw1 : |p.1|^(s-1/2)*|p.2|^(-s-1/2) =
      |p.1|^(-1 : ℝ)*|p.1/p.2|^(s+1/2) := by
    rw [abs_div,Real.div_rpow hU.le hV.le,
      div_eq_mul_inv (|p.1|^(s+1/2)) (|p.2|^(s+1/2)),← Real.rpow_neg hV.le,
      ← mul_assoc,← Real.rpow_add hU]
    congr 1 <;> congr 1 <;> ring
  have hsplit : |p.1/p.2|^(s+1/2) = |p.1/p.2|^s*|p.1/p.2|^(1/2 : ℝ) :=
    Real.rpow_add hx _ _
  have hw2 : |p.1|^s*|p.2|^(-s-1) = |p.1/p.2|^s/|p.2| := by
    rw [abs_div,Real.div_rpow hU.le hV.le,div_eq_mul_inv,div_eq_mul_inv,
      ← Real.rpow_neg hV.le,← Real.rpow_neg_one, mul_assoc,← Real.rpow_add hV]
    congr 1
  have hrem1 : |partialU D (partialV D (fun q => phi q-GarfExact.phi c q)) p| ≤
      (B*M)/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := by
    calc
      _ ≤ B*r*(|p.1|^(-1 : ℝ)*|p.1/p.2|^s*|p.1/p.2|^(1/2 : ℝ)) := by simpa only [hw1,hsplit,mul_assoc] using hUV
      _ = B*(r*|p.1| *|p.1/p.2|^s)/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := by
        rw [Real.rpow_neg_one]; field_simp
      _ ≤ _ := by gcongr
  have hrem2 : |partialV D (partialV D (fun q => phi q-GarfExact.phi c q)) p| ≤
      (B*M)/|p.1|^2*|p.1/p.2|^(3/2 : ℝ) := by
    calc
      _ ≤ B*r*(|p.1/p.2|^s/|p.2|) := by simpa only [mul_assoc,hw2] using hVV
      _ = B*(r*|p.1| *|p.1/p.2|^s)/|p.1|^2*|p.1/p.2| := by
        rw [abs_div]; field_simp
      _ ≤ _ := by gcongr
  have hrem3 : |partialU D (partialV D (partialV D (fun q => phi q-GarfExact.phi c q))) p| ≤
      (B*M)/|p.1|^3*|p.1/p.2|^(3/2 : ℝ) := by
    calc
      _ ≤ B*(|p.1/p.2|^s/|p.2|) := by simpa only [mul_assoc,hw2] using hUVV
      _ = B*(|p.1|^2*|p.1/p.2|^s)/|p.1|^3*|p.1/p.2| := by
        rw [abs_div]; field_simp
      _ ≤ _ := by gcongr
  have hg : ContDiffOn ℝ 3 (GarfExact.phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num)).mono hsub
  have ev : EqOn (partialV D (fun q => phi q-GarfExact.phi c q))
      (fun q => partialV D phi q-partialV D (GarfExact.phi c) q) D :=
    fun q hq => partialV_sub (hD q hq) (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  have evv : EqOn (partialV D (partialV D (fun q => phi q-GarfExact.phi c q)))
      (fun q => partialV D (partialV D phi) q-partialV D (partialV D (GarfExact.phi c)) q) D := by
    intro q hq
    rw [partialV_congr ev hq,partialV_sub (hD q hq)
      (differentiableWithinAt_partialV (hf.of_le (by norm_num)) hD hq)
      (differentiableWithinAt_partialV (hg.of_le (by norm_num)) hD hq)]
  have euv : partialU D (partialV D (fun q => phi q-GarfExact.phi c q)) p =
      partialU D (partialV D phi) p-partialU D (partialV D (GarfExact.phi c)) p := by
    rw [partialU_congr ev hp,partialU_sub (hD p hp)
      (differentiableWithinAt_partialV (hf.of_le (by norm_num)) hD hp)
      (differentiableWithinAt_partialV (hg.of_le (by norm_num)) hD hp)]
  have euvv : partialU D (partialV D (partialV D (fun q => phi q-GarfExact.phi c q))) p =
      partialU D (partialV D (partialV D phi)) p-partialU D (partialV D (partialV D (GarfExact.phi c))) p := by
    rw [partialU_congr evv hp,partialU_sub (hD p hp)
      (differentiableWithinAt_partialV (contDiffOn_partialV hf hD) hD hp)
      (differentiableWithinAt_partialV (contDiffOn_partialV hg hD) hD hp)]
  have egv : EqOn (partialV D (GarfExact.phi c)) (partialV D0 (GarfExact.phi c)) D :=
    fun q hq => Model2.partialV_subset hsub hD hq
      ((garfExact_smooth c).2.differentiableOn (by simp) q (hsub hq))
  have hgV2 : ContDiffOn ℝ 2 (partialV D0 (GarfExact.phi c)) D0 :=
    contDiffOn_partialV ((garfExact_smooth c).2.of_le (by simp)) garfExact_uniqueDiff
  have egvv : EqOn (partialV D (partialV D (GarfExact.phi c)))
      (partialV D0 (partialV D0 (GarfExact.phi c))) D := by
    intro q hq
    rw [partialV_congr egv hq]
    exact Model2.partialV_subset hsub hD hq (hgV2.differentiableOn (by norm_num) q (hsub hq))
  have eg1 : partialU D (partialV D (GarfExact.phi c)) p =
      partialU D0 (partialV D0 (GarfExact.phi c)) p := by
    rw [partialU_congr egv hp]
    exact Model2.partialU_subset hsub hD hp (hgV2.differentiableOn (by norm_num) p hp0)
  have eg3 : partialU D (partialV D (partialV D (GarfExact.phi c))) p =
      partialU D0 (partialV D0 (partialV D0 (GarfExact.phi c))) p := by
    rw [partialU_congr egvv hp]
    exact Model2.partialU_subset hsub hD hp
      ((contDiffOn_partialV (n := 1) hgV2 garfExact_uniqueDiff).differentiableOn (by norm_num) p hp0)
  have hgar := GarfEight.garfEight_sourceBounds c hc hp0
  have hn1 : |p.1|^(-(3:ℝ)/2)*|p.2|^(-(1:ℝ)/2) =
      1/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := by
    rw [← (higherU_weight_identities hU hV).1,← abs_div,Real.rpow_neg hU.le,Real.rpow_two]; ring
  have hn2 : |p.1|^(-(1:ℝ)/2)*|p.2|^(-(3:ℝ)/2) =
      1/|p.1|^2*|p.1/p.2|^(3/2 : ℝ) := by
    rw [abs_div,Real.div_rpow hU.le hV.le]
    simp only [div_eq_mul_inv,← Real.rpow_neg hV.le]
    change |p.1|^(-(1:ℝ)/2)*|p.2|^(-(3:ℝ)/2) =
      1/|p.1|^2*(|p.1|^(3/2 : ℝ)*|p.2|^(-(3/2 : ℝ)))
    rw [show 1/|p.1|^2*(|p.1|^(3/2 : ℝ)*|p.2|^(-(3/2 : ℝ))) =
      (|p.1|^(-2 : ℝ)*|p.1|^(3/2 : ℝ))*|p.2|^(-(3/2 : ℝ)) from by
        rw [Real.rpow_neg hU.le,Real.rpow_two]; ring,← Real.rpow_add hU]
    norm_num
  have hn3 : |p.1*p.2|^(-(3:ℝ)/2) =
      1/|p.1|^3*|p.1/p.2|^(3/2 : ℝ) := by
    rw [abs_mul,Real.mul_rpow hU.le hV.le,abs_div,Real.div_rpow hU.le hV.le,
      div_eq_mul_inv (|p.1|^(3/2 : ℝ)) (|p.2|^(3/2 : ℝ)),← Real.rpow_neg hV.le]
    rw [show 1/|p.1|^3*(|p.1|^(3/2 : ℝ)*|p.2|^(-(3/2 : ℝ))) =
      (|p.1|^(-3 : ℝ)*|p.1|^(3/2 : ℝ))*|p.2|^(-(3/2 : ℝ)) from by
        rw [Real.rpow_neg hU.le,Real.rpow_ofNat]; ring,← Real.rpow_add hU]
    norm_num
  rw [euv] at hrem1
  rw [evv hp] at hrem2
  rw [euvv] at hrem3
  have g1 : |partialU D (partialV D (GarfExact.phi c)) p| ≤
      1/|p.1|^2*|p.1/p.2|^(1/2 : ℝ) := by rw [eg1]; simpa only [hn1] using hgar.2.2.1
  have g2 : |partialV D (partialV D (GarfExact.phi c)) p| ≤
      1/|p.1|^2*|p.1/p.2|^(3/2 : ℝ) := by rw [egvv hp]; simpa only [hn2] using hgar.2.2.2.1
  have g3 : |partialU D (partialV D (partialV D (GarfExact.phi c))) p| ≤
      1/|p.1|^3*|p.1/p.2|^(3/2 : ℝ) := by rw [eg3]; simpa only [hn3] using hgar.2.2.2.2.1
  refine ⟨?_,?_,?_⟩
  · have ht := (abs_add_le (partialU D (partialV D phi) p-partialU D (partialV D (GarfExact.phi c)) p)
        (partialU D (partialV D (GarfExact.phi c)) p)).trans (add_le_add hrem1 g1)
    convert ht using 1 <;> (try simp only [sub_add_cancel]); ring
  · have ht := (abs_add_le (partialV D (partialV D phi) p-partialV D (partialV D (GarfExact.phi c)) p)
        (partialV D (partialV D (GarfExact.phi c)) p)).trans (add_le_add hrem2 g2)
    convert ht using 1 <;> (try simp only [sub_add_cancel]); ring
  · have ht := (abs_add_le (partialU D (partialV D (partialV D phi)) p-partialU D (partialV D (partialV D (GarfExact.phi c))) p)
        (partialU D (partialV D (partialV D (GarfExact.phi c))) p)).trans (add_le_add hrem3 g3)
    convert ht using 1 <;> (try simp only [sub_add_cancel]); ring

end CriticalCollapse.RiEps
