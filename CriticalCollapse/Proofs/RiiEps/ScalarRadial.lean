module

public import CriticalCollapse.Proofs.RiiEps.ScalarAssembly

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node RIIE2-M (source L.896–898; review C4): the scalar radial
quotients with independent nonnegative source majorants and one comparison
constant. The denominator loss is included in the powers C²,C⁵,C⁸. -/
theorem scalar_weighted_quotients {f1 f2 f3 r1 r2 r3 C D P1 P2 P3 R2 R3 : ℝ}
    (hC : 1 ≤ C) (hD : 0 < D) (hr1 : D/C ≤ r1)
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hP3 : 0 ≤ P3)
    (hR2 : 0 ≤ R2) (hR3 : 0 ≤ R3)
    (hf1 : |f1| ≤ C*P1) (hf2 : |f2| ≤ C*P2) (hf3 : |f3| ≤ C*P3)
    (hr2 : |r2| ≤ C*R2) (hr3 : |r3| ≤ C*R3) :
    |f1/r1| ≤ C^2*(P1/D) ∧
    |f2/r1^2-r2*f1/r1^3| ≤ C^5*(P2/D^2+R2*P1/D^3) ∧
    |f3/r1^3-3*r2*f2/r1^4-r3*f1/r1^4+3*r2^2*f1/r1^5| ≤
      C^8*(P3/D^3+3*R2*P2/D^4+R3*P1/D^4+3*R2^2*P1/D^5) := by
  have hC0 : 0 < C := by linarith
  have hd : 0 < D/C := div_pos hD hC0
  have hr : 0 < r1 := hd.trans_le hr1
  have hc35 : C^3 ≤ C^5 := pow_le_pow_right₀ hC (by omega)
  have hc48 : C^4 ≤ C^8 := pow_le_pow_right₀ hC (by omega)
  have hc68 : C^6 ≤ C^8 := pow_le_pow_right₀ hC (by omega)
  have h1 : |f1/r1| ≤ C^2*(P1/D) := by
    calc
      _ = |f1|/r1 := by rw [abs_div, abs_of_pos hr]
      _ ≤ (C*P1)/(D/C) := by gcongr
      _ = _ := by field_simp <;> ring
  have h2 : |f2/r1^2-r2*f1/r1^3| ≤ C^5*(P2/D^2+R2*P1/D^3) := by
    calc
      _ ≤ |f2/r1^2|+|r2*f1/r1^3| := abs_sub _ _
      _ = |f2|/r1^2+|r2| * |f1|/r1^3 := by
        simp only [abs_div, abs_mul, abs_pow, abs_of_pos hr]
      _ ≤ (C*P2)/(D/C)^2+(C*R2)*(C*P1)/(D/C)^3 := by gcongr
      _ = C^3*(P2/D^2)+C^5*(R2*P1/D^3) := by field_simp <;> ring
      _ ≤ _ := by
        have hp : 0 ≤ P2/D^2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hc35 hp]
  have h3 : |f3/r1^3-3*r2*f2/r1^4-r3*f1/r1^4+3*r2^2*f1/r1^5| ≤
      C^8*(P3/D^3+3*R2*P2/D^4+R3*P1/D^4+3*R2^2*P1/D^5) := by
    calc
      _ ≤ |f3/r1^3|+|3*r2*f2/r1^4|+|r3*f1/r1^4|+|3*r2^2*f1/r1^5| := by
        have h := abs_add_le (f3/r1^3-3*r2*f2/r1^4-r3*f1/r1^4) (3*r2^2*f1/r1^5)
        have h' := abs_sub (f3/r1^3-3*r2*f2/r1^4) (r3*f1/r1^4)
        have h'' := abs_sub (f3/r1^3) (3*r2*f2/r1^4)
        linarith
      _ = |f3|/r1^3+3* |r2| * |f2|/r1^4+|r3| * |f1|/r1^4+
          3* |r2|^2* |f1|/r1^5 := by
        simp only [abs_div, abs_mul, abs_pow, abs_of_pos hr]
        norm_num
      _ ≤ (C*P3)/(D/C)^3+3*(C*R2)*(C*P2)/(D/C)^4+
          (C*R3)*(C*P1)/(D/C)^4+3*(C*R2)^2*(C*P1)/(D/C)^5 := by gcongr
      _ = C^4*(P3/D^3)+C^6*(3*R2*P2/D^4+R3*P1/D^4)+
          C^8*(3*R2^2*P1/D^5) := by field_simp <;> ring
      _ ≤ _ := by
        have hp : 0 ≤ P3/D^3 := by positivity
        have hq : 0 ≤ 3*R2*P2/D^4+R3*P1/D^4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hc48 hp,
          mul_le_mul_of_nonneg_right hc68 hq]
  exact ⟨h1,h2,h3⟩

/-- Graph node RIIE2-M (source L.2726; review C4), scalar clause from the
explicit G rows: all three actual radial derivatives obey the full weighted
bounds. Every derivative uses its original domain; the hypotheses here are
precisely the scalar/radius rows used by this helper, not a full-node export. -/
theorem scalar_within_bounds_of_rows {n U t C : ℝ} {I J : Set ℝ}
    {f r : ℝ → ℝ} {v : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hC : 1 ≤ C) (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hv : v ∈ I) (hmap : MapsTo r I J)
    (hf : ContDiffOn ℝ 3 f J) (hr : ContDiffOn ℝ 3 r I)
    (hr1 : (U^(3-1/(2*n))+t^(2*n-1))/C ≤ derivWithin r I v)
    (hf1 : |derivWithin (f ∘ r) I v| ≤ C*stripScalarWeight n U t 1)
    (hf2 : |iteratedDerivWithin 2 (f ∘ r) I v| ≤ C*stripScalarWeight n U t 2)
    (hf3 : |iteratedDerivWithin 3 (f ∘ r) I v| ≤ C*stripScalarWeight n U t 3)
    (hr2 : |iteratedDerivWithin 2 r I v| ≤ C*stripRadiusWeight n U t 2)
    (hr3 : |iteratedDerivWithin 3 r I v| ≤ C*stripRadiusWeight n U t 3) :
    |iteratedDerivWithin 1 f J (r v)| ≤
      C^2*(U^(-(1 : ℝ))+t^((1 : ℝ)/2)*U^(-radialCost n 1)) ∧
    |iteratedDerivWithin 2 f J (r v)| ≤
      C^5*(2*U^(-(2 : ℝ))+6*t^((1 : ℝ)/2)*U^(-radialCost n 2)) ∧
    |iteratedDerivWithin 3 f J (r v)| ≤
      C^8*(8*U^(-(3 : ℝ))+73*t^((1 : ℝ)/2)*U^(-radialCost n 3)) := by
  have hC0 : 0 < C := by linarith
  have hD : 0 < U^(3-1/(2*n))+t^(2*n-1) := by positivity
  have hne : derivWithin r I v ≠ 0 :=
    ((div_pos hD hC0).trans_le hr1).ne'
  have hs (j : ℕ) : 0 ≤ stripScalarWeight n U t j := by
    dsimp [stripScalarWeight]
    split_ifs <;> positivity
  have hz (j : ℕ) : 0 ≤ stripRadiusWeight n U t j := by
    dsimp [stripRadiusWeight]
    positivity
  obtain ⟨hq1, hq2, hq3⟩ := scalar_weighted_quotients hC hD hr1
    (hs 1) (hs 2) (hs 3) (hz 2) (hz 3) hf1 hf2 hf3 hr2 hr3
  have hm1 := scalar_majorant_1 hn hU hU1 ht ht1
  have hm2 := scalar_majorant_2 hn hU hU1 ht ht1
  have hm3 := scalar_majorant_3 hn hU hU1 ht ht1
  dsimp only at hm1 hm2 hm3
  have hfv := hf (r v) (hmap hv)
  have hrv := hr v hv
  rw [iteratedDerivWithin_one,
    BondiConv2.radialFirst (hfv.differentiableWithinAt (by norm_num))
      (hrv.differentiableWithinAt (by norm_num)) hmap hne,
    BondiConv2.radialSecond (hfv.of_le (by norm_num)) (hrv.of_le (by norm_num)) hJ hI hv hmap hne,
    BondiConv2.radialThird hfv hrv hJ hI hv hmap hne]
  exact ⟨hq1.trans (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hm1) (by positivity)),
    hq2.trans (mul_le_mul_of_nonneg_left hm2 (by positivity)),
    hq3.trans (mul_le_mul_of_nonneg_left hm3 (by positivity))⟩


/-- Graph node RIIE2-M (review C4): nonnegative scalar majorants can be
weakened to the common printed exponent with one explicit coefficient. -/
private theorem scalar_printed_comparison {C A B H a b X : ℝ} {e : ℕ}
    (hC : 1 ≤ C) (he : e ≤ 8) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ 74) (hb : b ≤ 74)
    (hHB : H ≤ B) (hX : X ≤ C^e*(a*A+b*H)) :
    X ≤ 74*C^8*(A+B) := by
  have hstep : a*A+b*H ≤ 74*(A+B) := by
    have h1 := mul_le_mul_of_nonneg_right ha hA
    have h2 := (mul_le_mul_of_nonneg_left hHB hb0).trans
      (mul_le_mul_of_nonneg_right hb (hH.trans hHB))
    nlinarith
  calc
    X ≤ C^e*(a*A+b*H) := hX
    _ ≤ C^8*(a*A+b*H) := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hC he) (by positivity)
    _ ≤ C^8*(74*(A+B)) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = _ := by ring

/-- Graph node RIIE2-M (source L.2726; review C4): the complete printed scalar
family at positive |w| from the explicit G scalar/radius rows, with comparison
constant 74*C^8. This is the scalar clause, not the full four-field node. -/
theorem scalar_printed_bounds_of_rows {n U t C : ℝ} {I J : Set ℝ}
    {f r : ℝ → ℝ} {v : ℝ} (hn : 4 ≤ n)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1)
    (hC : 1 ≤ C) (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hv : v ∈ I) (hmap : MapsTo r I J)
    (hf : ContDiffOn ℝ 3 f J) (hr : ContDiffOn ℝ 3 r I)
    (hr1 : (U^(3-1/(2*n))+t^(2*n-1))/C ≤ derivWithin r I v)
    (hf1 : |derivWithin (f ∘ r) I v| ≤ C*stripScalarWeight n U t 1)
    (hf2 : |iteratedDerivWithin 2 (f ∘ r) I v| ≤ C*stripScalarWeight n U t 2)
    (hf3 : |iteratedDerivWithin 3 (f ∘ r) I v| ≤ C*stripScalarWeight n U t 3)
    (hr2 : |iteratedDerivWithin 2 r I v| ≤ C*stripRadiusWeight n U t 2)
    (hr3 : |iteratedDerivWithin 3 r I v| ≤ C*stripRadiusWeight n U t 3) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |iteratedDerivWithin j f J (r v)| ≤
        74*C^8*(U^(-(j : ℝ))+t^((1 : ℝ)/2)*U^(-(20 : ℝ))) := by
  obtain ⟨h1, h2, h3⟩ := scalar_within_bounds_of_rows hn hU hU1 ht ht1 hC
    hI hJ hv hmap hf hr hr1 hf1 hf2 hf3 hr2 hr3
  obtain ⟨hc1, hc2, hc3⟩ := radial_cost_bounds hn
  have hrem (K : ℝ) (hK : K ≤ 20) :
      t^((1 : ℝ)/2)*U^(-K) ≤ t^((1 : ℝ)/2)*U^(-(20 : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)) (by positivity)
  have hrem1 := hrem _ (hc1.trans (by norm_num))
  have hrem2 := hrem _ (hc2.trans (by norm_num))
  have hrem3 := hrem _ (hc3.trans (by norm_num))
  intro j hj hj3
  interval_cases j
  all_goals norm_num only [Nat.cast_ofNat]
  · have h1' : |iteratedDerivWithin 1 f J (r v)| ≤
        C^2*(1*U^(-(1 : ℝ))+1*(t^((1 : ℝ)/2)*U^(-radialCost n 1))) := by
      simpa only [one_mul] using h1
    refine scalar_printed_comparison (e := 2) (a := 1) (b := 1) hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrem1 h1' <;>
      norm_num <;> positivity
  · have h2' : |iteratedDerivWithin 2 f J (r v)| ≤
        C^5*(2*U^(-(2 : ℝ))+6*(t^((1 : ℝ)/2)*U^(-radialCost n 2))) := by
      convert h2 using 1 <;> ring
    refine scalar_printed_comparison (e := 5) (a := 2) (b := 6) hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrem2 h2' <;>
      norm_num <;> positivity
  · have h3' : |iteratedDerivWithin 3 f J (r v)| ≤
        C^8*(8*U^(-(3 : ℝ))+73*(t^((1 : ℝ)/2)*U^(-radialCost n 3))) := by
      convert h3 using 1 <;> ring
    refine scalar_printed_comparison (e := 8) (a := 8) (b := 73) hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrem3 h3' <;>
      norm_num <;> positivity

end CriticalCollapse.RiiEps
