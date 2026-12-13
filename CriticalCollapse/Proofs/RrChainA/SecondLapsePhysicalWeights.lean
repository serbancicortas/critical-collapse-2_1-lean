module

public import CriticalCollapse.Proofs.RrChainA.PhysicalLapseDifferenceSecond
public import CriticalCollapse.Proofs.GarfEight.Size

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Rij276

/-- R63B-4 K5e, arXiv v1 L.1244 and corrected seam terms. The three
uniform signed-lapse estimates bound the physical second jet with all
three anomaly weights and the cosmological shift. -/
theorem r63b4_secondLapsePhysicalWeights {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {Λ c A B₀ B₁ B₂ C₀ C H₀ H₁ H₂ : ℝ}
    (hs : IsDoubleNullSolution 2 Λ G Ω r φ) (hG : G ⊆ D0) (hc : |c| ≤ 1)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    {p : ℝ × ℝ} (hp : p ∈ G) (hrU : r p ≤ |p.1|) :
    let U := |p.1|
    let V := |p.2|
    let X := U/V
    let d := c^2
    let L := logLapseError Ω c
    Ω p ≤ A*X^d →
    |partialV G (fun q => Real.log (Ω q)) p| ≤ C/V →
    |Ω p-lapse c p| ≤ B₀*r p*(U^(2*d+1/2)*V^(-2*d+1/2))+C₀*lapse c p*|H₀| →
    |partialV G L p-H₁| ≤ B₁*r p*(U^(d+1/2)*V^(-d-1/2)) →
    |partialV G (partialV G L) p+Λ/2-H₂| ≤ B₂*X^(d+1) →
    |partialV G (partialV G Ω) p-partialV G (partialV G (lapse c)) p| ≤
      (2*B₀+A*(B₂+|Λ|/2+(C+1)*B₁))*X^(2*d+3/2)+
        X^d*(A*|H₂|+A*(C+1)*|H₁|/V+2*C₀*|H₀|/V^2) := by
  intro U V X d L hΩ hCrude hZero hFirst hSecond
  have hp0 := hG hp
  have hU : 0 < U := abs_pos.mpr (hp0.1.trans_lt hp0.2).ne
  have hV : 0 < V := abs_pos.mpr hp0.2.ne
  have hX : 1 ≤ X := by
    apply (le_div_iff₀ hV).2
    dsimp [U,V]
    rw [one_mul,abs_of_neg hp0.2,abs_of_neg (hp0.1.trans_lt hp0.2)]
    exact neg_le_neg hp0.1
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hWeight (s : ℝ) : U^s*V^(-s) = X^s := by
    rw [Real.rpow_neg hV.le,← div_eq_mul_inv,Real.div_rpow hU.le hV.le]
  have hA0 : r p*(U^(2*d+1/2)*V^(-2*d+1/2))/V^2 ≤ X^(2*d+3/2) := by
    calc
      _ ≤ U*(U^(2*d+1/2)*V^(-2*d+1/2))/V^2 := by gcongr
      _ = U^(2*d+3/2)*V^(-(2*d+3/2)) := by
        rw [show -2*d+1/2 = -(2*d+3/2)+2 by ring,Real.rpow_add hV,Real.rpow_two,
          show U^(2*d+3/2) = U*U^(2*d+1/2) by
            calc
              _ = U^((1:ℝ)+(2*d+1/2)) := by congr 1; ring
              _ = _ := by rw [Real.rpow_add hU,Real.rpow_one]]
        field_simp
      _ = _ := hWeight _
  have hA1 : r p*(U^(d+1/2)*V^(-d-1/2))/V ≤ X^(d+3/2) := by
    calc
      _ ≤ U*(U^(d+1/2)*V^(-d-1/2))/V := by gcongr
      _ = U^(d+3/2)*V^(-(d+3/2)) := by
        rw [show -d-1/2 = -(d+3/2)+1 by ring,Real.rpow_add hV,Real.rpow_one,
          show U^(d+3/2) = U*U^(d+1/2) by
            calc
              _ = U^((1:ℝ)+(d+1/2)) := by congr 1; ring
              _ = _ := by rw [Real.rpow_add hU,Real.rpow_one]]
        field_simp
      _ = _ := hWeight _
  have hRef := (GarfEight.garfEight_lapseSize c hp0).2.2.1
  have hE₁ : |partialV G L p| ≤ B₁*r p*(U^(d+1/2)*V^(-d-1/2))+|H₁| := by
    simpa only [sub_add_cancel] using (abs_add_le (partialV G L p-H₁) H₁).trans
      (add_le_add hFirst le_rfl)
  have hE₂ : |partialV G (partialV G L) p| ≤ (B₂+|Λ|/2)*X^(d+1)+|H₂| := by
    let j := partialV G (partialV G L) p
    have hBound := (abs_sub (j+Λ/2-H₂+H₂) (Λ/2)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hSecond le_rfl)) le_rfl)
    rw [sub_add_cancel,add_sub_cancel_right,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hBound
    have hShift : |Λ|/2 ≤ (|Λ|/2)*X^(d+1) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX (by dsimp [d]; positivity))
    have hh := hBound.trans (add_le_add le_rfl hShift)
    linarith only [hh]
  have hTerm₀ : (2/V^2)*|Ω p-lapse c p| ≤
      2*B₀*X^(2*d+3/2)+2*C₀*X^d*|H₀|/V^2 := by
    have hh := mul_le_mul_of_nonneg_left hZero (by positivity : 0 ≤ 2/V^2)
    refine hh.trans ?_
    have hRef' : lapse c p ≤ X^d := hRef
    calc
      _ = 2*B₀*(r p*(U^(2*d+1/2)*V^(-2*d+1/2))/V^2)+
          2*C₀*lapse c p*|H₀|/V^2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA0 (by positivity))
        (by gcongr)
  have hTerm₁ : ((C+1)/V)*|partialV G L p| ≤
      (C+1)*B₁*X^(d+3/2)+(C+1)*|H₁|/V := by
    have hh := mul_le_mul_of_nonneg_left hE₁ (by positivity : 0 ≤ (C+1)/V)
    refine hh.trans ?_
    calc
      _ = (C+1)*B₁*(r p*(U^(d+1/2)*V^(-d-1/2))/V)+(C+1)*|H₁|/V := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hA1 (by positivity)) le_rfl
  have hPow : X^(d+1) ≤ X^(d+3/2) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hTerm₂ : |partialV G (partialV G L) p| ≤ (B₂+|Λ|/2)*X^(d+3/2)+|H₂| :=
    hE₂.trans (add_le_add (mul_le_mul_of_nonneg_left hPow (by positivity)) le_rfl)
  have hPos : 0 ≤ Ω p := (hs.2.2.2.2.2.1 p hp).le
  calc
    _ ≤ (2/V^2)*|Ω p-lapse c p|+
        Ω p*(|partialV G (partialV G L) p|+((C+1)/V)*|partialV G L p|) :=
      r63b4_secondPhysicalLapseDifference hs hG hc hp hCrude
    _ ≤ (2*B₀*X^(2*d+3/2)+2*C₀*X^d*|H₀|/V^2)+
        (A*X^d)*(((B₂+|Λ|/2)*X^(d+3/2)+|H₂|)+
          ((C+1)*B₁*X^(d+3/2)+(C+1)*|H₁|/V)) :=
      add_le_add hTerm₀ (mul_le_mul hΩ (add_le_add hTerm₂ hTerm₁) (by positivity)
        (hPos.trans hΩ))
    _ = _ := by rw [show 2*d+3/2 = d+(d+3/2) by ring,Real.rpow_add hXp]; ring

end CriticalCollapse.RrChainA
