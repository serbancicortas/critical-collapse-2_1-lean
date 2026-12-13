module

public import CriticalCollapse.Proofs.Ria279.LapseSecondFormula
public import CriticalCollapse.Proofs.Ria279.LapseRestriction
public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull GarfExact Rij276 Ria279

/-- R63B-4 K5e (RR-63B-STEPS §5.2). The second physical lapse
difference carries the three anomaly weights after differentiating the
product. Here D0, D1 and D2 denote the three nonnegative anomaly sizes,
already set to zero below the seam. -/
private theorem secondLapseProductBound {X W r x A B M D0 D1 D2 Ω G q qG s sG Λ : ℝ}
    (hX : 1 ≤ X) (hW : 0 < W) (hr : 0 ≤ r) (hrX : r ≤ X*W)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (_hD2 : 0 ≤ D2) (hΩ0 : 0 ≤ Ω)
    (hΩ : Ω ≤ A*X^x) (hDiff : |Ω-G| ≤ B*(r*W*X^(2*x+1/2)+X^x*D0))
    (hq : |q| ≤ M/W) (hqG : |qG| ≤ 1/W)
    (hsG : |sG| ≤ 1/W^2)
    (hFirst : |q-qG| ≤ B*r*X^(x+1/2)+D1)
    (hSecond : |s-sG+Λ/2| ≤ B*X^(x+1)+D2) (hx : 0 ≤ x) :
    |Ω*(s+q^2)-G*(sG+qG^2)| ≤
      (2*B+A*(B+(M+1)*B+|Λ|/2))*X^(2*x+3/2) +
      X^x*(A*D2+A*(M+1)*D1/W+2*B*D0/W^2) := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hEq : Ω*(s+q^2)-G*(sG+qG^2) =
      (Ω-G)*(sG+qG^2)+Ω*((s-sG)+(q-qG)*(q+qG)) := by ring
  have hRef : |sG+qG^2| ≤ 2/W^2 := by
    have hsq := (sq_le_sq₀ (abs_nonneg qG) (by positivity : 0 ≤ 1/W)).2 hqG
    calc
      _ ≤ |sG|+|qG^2| := abs_add_le _ _
      _ ≤ 1/W^2+(1/W)^2 := by
        rw [abs_pow]
        exact add_le_add hsG hsq
      _ = _ := by ring
  have hZero : |Ω-G| * |sG+qG^2| ≤ 2*B*X^(2*x+3/2)+X^x*(2*B*D0/W^2) := by
    calc
      _ ≤ B*(r*W*X^(2*x+1/2)+X^x*D0)*(2/W^2) :=
        mul_le_mul hDiff hRef (abs_nonneg _) (by positivity)
      _ ≤ B*((X*W)*W*X^(2*x+1/2)+X^x*D0)*(2/W^2) := by gcongr
      _ = _ := by
        rw [show 2*x+3/2 = 1+(2*x+1/2) by ring, Real.rpow_add hXp (1:ℝ), Real.rpow_one]
        field_simp
  have hSum : |q+qG| ≤ (M+1)/W :=
    (abs_add_le _ _).trans ((add_le_add hq hqG).trans_eq (by ring))
  have hFirstTerm : |q-qG| * |q+qG| ≤ (M+1)*B*X^(x+3/2)+(M+1)*D1/W := by
    calc
      _ ≤ (B*r*X^(x+1/2)+D1)*((M+1)/W) :=
        mul_le_mul hFirst hSum (abs_nonneg _) (by positivity)
      _ ≤ (B*(X*W)*X^(x+1/2)+D1)*((M+1)/W) := by gcongr
      _ = _ := by
        rw [show x+3/2 = 1+(x+1/2) by ring, Real.rpow_add hXp (1:ℝ), Real.rpow_one]
        field_simp
  have hSecondTerm : |s-sG| ≤ (B+|Λ|/2)*X^(x+3/2)+D2 := by
    have hp := Real.rpow_le_rpow_of_exponent_le hX (show x+1 ≤ x+3/2 by linarith)
    have hone := Real.one_le_rpow hX (show 0 ≤ x+3/2 by linarith)
    have hh : |s-sG| ≤ |s-sG+Λ/2|+|Λ|/2 := by
      convert abs_sub (s-sG+Λ/2) (Λ/2) using 1
      · ring_nf
      · rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ B*X^(x+1)+D2+|Λ|/2 := hh.trans (add_le_add hSecond le_rfl)
      _ ≤ B*X^(x+3/2)+D2+(|Λ|/2)*X^(x+3/2) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp hB) le_rfl)
          (le_mul_of_one_le_right (by positivity) hone)
      _ = _ := by ring
  rw [hEq]
  calc
    _ ≤ |Ω-G| * |sG+qG^2|+Ω*(|s-sG|+|q-qG| * |q+qG|) := by
      have ht := abs_add_le (s-sG) ((q-qG)*(q+qG))
      rw [abs_mul] at ht
      have htri := abs_add_le ((Ω-G)*(sG+qG^2)) (Ω*((s-sG)+(q-qG)*(q+qG)))
      rw [abs_mul,abs_mul,abs_of_nonneg hΩ0] at htri
      exact htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hΩ0))
    _ ≤ (2*B*X^(2*x+3/2)+X^x*(2*B*D0/W^2))+
        (A*X^x)*(((B+|Λ|/2)*X^(x+3/2)+D2)+((M+1)*B*X^(x+3/2)+(M+1)*D1/W)) := by
      exact add_le_add hZero (mul_le_mul hΩ (add_le_add hSecondTerm hFirstTerm)
        (by positivity) (by positivity))
    _ = _ := by
      rw [show 2*x+3/2 = x+(x+3/2) by ring, Real.rpow_add hXp x (x+3/2)]
      ring

/-- R63B-4 K5e (RR-63B-STEPS §5.2). On the closed source region, the
K4d–e and shifted K5d bounds imply the second physical lapse difference.
The right-hand side retains every seam contribution, including the
order-zero integral. -/
theorem r63b4_secondLapseDifferenceWithAnomalies {S : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {c Λ A B M A0 A1 A2 : ℝ}
    (hs : IsDoubleNullSolution 2 Λ S Ω r φ) (hS : S ⊆ D0) (hc : |c| ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ S) (hr₀ : 0 ≤ r p) (hr : r p ≤ |p.1|)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) :
    let X := |p.1|/|p.2|
    let W := |p.2|
    let L := logLapseError Ω c
    Ω p ≤ A*X^(c^2) →
    |Ω p-lapse c p| ≤ B*(r p*W*X^(2*c^2+1/2)+X^(c^2)*A0) →
    |partialV S (fun q => Real.log (Ω q)) p| ≤ M/W →
    |partialV S L p| ≤ B*r p*X^(c^2+1/2)+A1 →
    |partialV S (partialV S L) p+Λ/2| ≤ B*X^(c^2+1)+A2 →
    |partialV S (partialV S Ω) p-partialV S (partialV S (lapse c)) p| ≤
      (2*B+A*(B+(M+1)*B+|Λ|/2))*X^(2*c^2+3/2)+
      X^(c^2)*(A*A2+A*(M+1)*A1/W+2*B*A0/W^2) := by
  intro X W L hΩ hDiff hCrude hFirst hSecond
  have hp0 := hS hp
  have hW : 0 < W := abs_pos.mpr hp0.2.ne
  have hVU : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hp0.2,abs_of_neg (hp0.1.trans_lt hp0.2)]
    exact neg_le_neg hp0.1
  have hX : 1 ≤ X := (le_div_iff₀ hW).2 (by simpa using hVU)
  have hrX : r p ≤ X*W := by
    dsimp only [X]
    rwa [div_mul_cancel₀ _ hW.ne']
  have hg := Model2.isDoubleNullSolution_mono (garfExact_solution c 2 le_rfl) hS hs.2.1
  have hΩpos := hs.2.2.2.2.2.1
  have hGpos := hg.2.2.2.2.2.1
  let ℓ := fun q => Real.log (Ω q)
  let g := fun q => Real.log (lapse c q)
  have hℓ : ContDiffOn ℝ 2 ℓ S := hs.2.2.1.log (fun q hq => (hΩpos q hq).ne')
  have hg0 := garfExact_solution c 2 le_rfl
  have hlg0 : ContDiffOn ℝ 2 g D0 :=
    hg0.2.2.1.log (fun q hq => (hg0.2.2.2.2.2.1 q hq).ne')
  have hlg : ContDiffOn ℝ 2 g S := hlg0.mono hS
  have hRef1 : |partialV S g p| ≤ 1/W := by
    rw [Model2.partialV_subset hS hs.2.1 hp (hlg0.differentiableOn (by norm_num) _ hp0)]
    have h := (GarfEight.garfEight_sourceBounds c hc hp0).2.2.2.2.2.2.1
    simpa only [W,Real.rpow_neg_one,one_div] using h
  have hRef2 : |partialV S (partialV S g) p| ≤ 1/W^2 := by
    rw [ribLapse2_second_restrict hS hs.2.1 hg0.2.1 hlg0 hp]
    have h := (GarfEight.garfEight_sourceBounds c hc hp0).2.2.2.2.2.2.2
    simpa only [W,show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg (abs_nonneg p.2),
      Real.rpow_two,one_div] using h
  have hId1 : partialV S L p = partialV S ℓ p-partialV S g p :=
    partialV_sub (hs.2.1 p hp) (hℓ.differentiableOn (by norm_num) _ hp)
      (hlg.differentiableOn (by norm_num) _ hp)
  have hId2 : partialV S (partialV S L) p =
      partialV S (partialV S ℓ) p-partialV S (partialV S g) p :=
    ribLapse2_second_sub hs.2.1 hℓ hlg hp
  rw [hId1] at hFirst
  rw [hId2] at hSecond
  rw [ribLapse2_second_formula hs.2.1 hs.2.2.1 hΩpos hp,
    ribLapse2_second_formula hg.2.1 hg.2.2.1 hGpos hp]
  exact secondLapseProductBound hX hW hr₀ hrX hA hB hM
    hA0 hA1 hA2 (hΩpos p hp).le hΩ hDiff hCrude hRef1 hRef2 hFirst hSecond (sq_nonneg c)

end CriticalCollapse.Prio7
