module

public import CriticalCollapse.Proofs.BnChainB.SourceDifferentiation

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-TU, positive-lapse third derivative
(BNCD-CLOSE §3.6). The positive squared lapse is reconstructed from
its log through exactly order three using only C3 regularity. -/
theorem bncdTU_lapse_third {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 3 Ω D)
    (hpos : ∀ p ∈ D, 0 < Ω p) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (partialV D Ω)) p = Ω p*
      ((partialV D (fun q => Real.log (Ω q)) p)^3+
        3*partialV D (fun q => Real.log (Ω q)) p*
          partialV D (partialV D (fun q => Real.log (Ω q))) p+
        partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p) := by
  have hell := hΩ.log (fun q hq => (hpos q hq).ne')
  have hΩ2 : ContDiffOn ℝ 2 Ω D := hΩ.of_le (by norm_num)
  have hΩ1 : ContDiffOn ℝ 1 Ω D := hΩ.of_le (by norm_num)
  have hW : ContDiffOn ℝ 2 (partialV D (fun q => Real.log (Ω q))) D :=
    Calc.contDiffOn_partialV hD hell
  have he : EqOn (partialV D Ω)
      (fun q => Ω q*partialV D (fun z => Real.log (Ω z)) q) D :=
    fun q hq => (bncdALG_lapse_derivative hD hΩ1 hq (hpos q hq)).1
  have he2 := Calc.iterate_partialV_congr 2 he hp
  change partialV D (partialV D (partialV D Ω)) p = partialV D (partialV D
    (fun q => Ω q*partialV D (fun z => Real.log (Ω z)) q)) p at he2
  rw [he2,bncdTU_second_product hD hΩ2 hW hp,
    (bncdALG_lapse_derivative hD hΩ1 hp (hpos p hp)).1,
    bncdALG_lapse_second hD hΩ2 hpos hp]
  ring

/-- Graph node BNCD-TU, all positive-lapse pure-jet bounds
(BNCD-CLOSE §3.6). One constant depending only on the lapse size and
the known logarithmic jets controls orders one through three. -/
theorem bncdTU_lapse_jet_bound (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (D : Set (ℝ × ℝ)) (Ω : ℝ × ℝ → ℝ),
      UniqueDiffOn ℝ D → ContDiffOn ℝ 3 Ω D → (∀ p ∈ D, 0 < Ω p) →
      ∀ p ∈ D, |Ω p| ≤ M →
      (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |((partialV D)^[k] (fun q => Real.log (Ω q))) p| ≤ N) →
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 → |((partialV D)^[k] Ω) p| ≤ C := by
  let C := 5*M*(N+1)^3+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D Ω hD hΩ hpos p hp hb hjets k hk1 hk3
  have h1 := hjets 1 (by norm_num) (by norm_num)
  have h2 := hjets 2 (by norm_num) (by norm_num)
  have h3 := hjets 3 (by norm_num) (by norm_num)
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply] at h1 h2 h3 ⊢
  have hlarge : M*(N^3+3*N^2+N) ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hM (pow_nonneg hN 3),mul_nonneg hM (sq_nonneg N)]
  have hsmall : M*N ≤ C := (mul_le_mul_of_nonneg_left
    (show N ≤ N^3+3*N^2+N by nlinarith [pow_nonneg hN 3,sq_nonneg N]) hM).trans hlarge
  have hmiddle : M*(N^2+N) ≤ C := (mul_le_mul_of_nonneg_left
    (show N^2+N ≤ N^3+3*N^2+N by nlinarith [pow_nonneg hN 3]) hM).trans hlarge
  interval_cases k <;> simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  · rw [(bncdALG_lapse_derivative hD (hΩ.of_le (by norm_num)) hp (hpos p hp)).1,abs_mul]
    exact (mul_le_mul hb h1 (abs_nonneg _) hM).trans hsmall
  · rw [bncdALG_lapse_second hD (hΩ.of_le (by norm_num)) hpos hp,abs_mul]
    apply le_trans _ hmiddle
    apply mul_le_mul hb _ (abs_nonneg _) hM
    exact (abs_add_le _ _).trans (add_le_add (by simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2) h2)
  · rw [bncdTU_lapse_third hD hΩ hpos hp,abs_mul]
    apply le_trans _ hlarge
    apply mul_le_mul hb _ (abs_nonneg _) hM
    calc
      _ ≤ |(partialV D (fun q => Real.log (Ω q)) p)^3|+
        |3*partialV D (fun q => Real.log (Ω q)) p*
          partialV D (partialV D (fun q => Real.log (Ω q))) p|+
        |partialV D (partialV D (partialV D (fun q => Real.log (Ω q)))) p| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ N^3+3*N^2+N := by
        simp only [abs_pow,abs_mul,show |(3 : ℝ)|=3 by norm_num]
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) h1 3,
          mul_le_mul h1 h2 (abs_nonneg _) hN]

end CriticalCollapse.BnChainB
