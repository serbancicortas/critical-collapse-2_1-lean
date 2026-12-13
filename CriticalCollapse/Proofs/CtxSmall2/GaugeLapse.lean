module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeRadiusSecond

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set CentreExt BdBondi DoubleNull CextO2

/-- Graph node CTX-PERS#step0:
the source `(K)` lapse bounds and the two gauge slopes give a
uniform positive interval for the normalized lapse. -/
theorem ctxPersStep0_lapse_interval_arithmetic {K Ω d₁ d₂ : ℝ}
    (hK : 0 < K) (hΩ₀ : 1 / K ≤ Ω) (hΩ₁ : Ω ≤ K)
    (hd₁₀ : 2 / K ≤ d₁) (hd₁₁ : d₁ ≤ 2*K)
    (hd₂₀ : 2 / K ≤ d₂) (hd₂₁ : d₂ ≤ 2*K) :
    1 / (4*K^3) ≤ Ω / (d₁*d₂) ∧ Ω / (d₁*d₂) ≤ K^3/4 := by
  have hd₁ : 0 < d₁ := lt_of_lt_of_le (by positivity) hd₁₀
  have hd₂ : 0 < d₂ := lt_of_lt_of_le (by positivity) hd₂₀
  have hprod : 0 < d₁*d₂ := mul_pos hd₁ hd₂
  have hΩ : 0 < Ω := lt_of_lt_of_le (by positivity) hΩ₀
  constructor
  · apply (le_div_iff₀ hprod).mpr
    have hden : d₁*d₂ ≤ 4*K^2 := by
      calc d₁*d₂ ≤ (2*K)*(2*K) := mul_le_mul hd₁₁ hd₂₁ hd₂.le (by positivity)
        _ = 4*K^2 := by ring
    have hK3 : 0 < 4*K^3 := by positivity
    have hnum : (d₁*d₂)/(4*K^3) ≤ 1/K := by
      apply (div_le_iff₀ hK3).mpr
      have heq : (1/K)*(4*K^3) = 4*K^2 := by
        field_simp
      rw [heq]
      exact hden
    have hnum' : (1/(4*K^3))*(d₁*d₂) ≤ 1/K := by
      simpa only [div_eq_mul_inv,one_mul,mul_one,mul_comm] using hnum
    exact hnum'.trans hΩ₀
  · apply (div_le_iff₀ hprod).mpr
    have hden : 4/K^2 ≤ d₁*d₂ := by
      have hh := mul_le_mul hd₁₀ hd₂₀ (by positivity : 0 ≤ 2/K) hd₁.le
      have heq : (2/K)*(2/K) = 4/K^2 := by
        field_simp
        ring
      simpa only [heq] using hh
    have heq : (K^3/4)*(4/K^2) = K := by
      field_simp
    have hh := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ K^3/4)
    rw [heq] at hh
    exact hΩ₁.trans hh

/-- Graph node CTX-PERS#step0:
the actual normalized lapse lies in a positive interval depending only
on the original `(K)` constant, at every point of every local triangle. -/
theorem ctxPersStep0_normalizedLapse_interval
    {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let I := Icc c b
    let f := C3Gauge.loc4GaugeMap Q r c
    let fi := Function.invFunOn f I
    let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
    ∀ p ∈ Q, 1/(4*K^3) ≤ Ωb (f p.1,f p.2) ∧
      Ωb (f p.1,f p.2) ≤ K^3/4 := by
  dsimp only
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let fi := Function.invFunOn f I
  let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
    (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  have hdif := (C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ).1
  have hj := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  intro p hp
  have hu : p.1 ∈ I := ⟨hp.1,hp.2.1.trans hp.2.2⟩
  have hv : p.2 ∈ I := ⟨hp.1.trans hp.2.1,hp.2.2⟩
  have huinv : fi (f p.1) = p.1 := hdif.leftInvOn hu
  have hvinv : fi (f p.2) = p.2 := hdif.leftInvOn hv
  change 1/(4*K^3) ≤ Ωb (f p.1,f p.2) ∧ Ωb (f p.1,f p.2) ≤ K^3/4
  dsimp [Ωb]
  rw [huinv,hvinv]
  exact ctxPersStep0_lapse_interval_arithmetic hK
    (by simpa only [one_div] using hb.lapseLower p (hsub hp))
    (hb.lapseUpper p (hsub hp))
    (hj.2.2.1 p.1 hu).2.1 (hj.2.2.1 p.1 hu).2.2
    (hj.2.2.1 p.2 hv).2.1 (hj.2.2.1 p.2 hv).2.2

/-- Graph node CTX-PERS#step0:
a two-sided positive interval for the lapse controls its logarithm,
which is the source variable `ω` in the normalized gauge. -/
theorem ctxPersStep0_abs_log_of_interval {B x : ℝ} (hB : 0 < B)
    (hlo : 1/B ≤ x) (hhi : x ≤ B) :
    |Real.log x| ≤ Real.log B := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have hll := Real.log_le_log (by positivity : 0 < 1/B) hlo
  have hru := Real.log_le_log hx hhi
  have hll' : -Real.log B ≤ Real.log x := by
    simpa only [one_div,Real.log_inv] using hll
  exact abs_le.mpr ⟨hll',hru⟩

/-- Graph node CTX-PERS#step0:
the normalized log lapse is bounded by `log(4 K³)` on each local
triangle, with the constant fixed before choosing the triangle. -/
theorem ctxPersStep0_normalizedLogLapse_value
    {Λ R a K c b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hcb : c < b) (hsub : centreTriangle c b ⊆ lowerRegion a D) :
    let Q := centreTriangle c b
    let I := Icc c b
    let f := C3Gauge.loc4GaugeMap Q r c
    let fi := Function.invFunOn f I
    let Ωb := fun p : ℝ × ℝ => Ω (fi p.1,fi p.2) /
      (derivWithin f I (fi p.1) * derivWithin f I (fi p.2))
    ∀ p ∈ Q, |Real.log (Ωb (f p.1,f p.2))| ≤ Real.log (4*K^3) := by
  dsimp only
  have hK1 := ctxPersStep0_one_le_K hdev ha hb
  have hK : 0 < K := by linarith
  let Q := centreTriangle c b
  let I := Icc c b
  let f := C3Gauge.loc4GaugeMap Q r c
  let fi := Function.invFunOn f I
  let Ωb := fun q : ℝ × ℝ => Ω (fi q.1,fi q.2) /
    (derivWithin f I (fi q.1) * derivWithin f I (fi q.2))
  change ∀ p ∈ Q, |Real.log (Ωb (f p.1,f p.2))| ≤ Real.log (4*K^3)
  intro p hp
  have hh := ctxPersStep0_normalizedLapse_interval ha hdev hb hcb hsub p hp
  have hB : 0 < 4*K^3 := by positivity
  have hhi : Ωb (f p.1,f p.2) ≤ 4*K^3 := by
    calc _ ≤ K^3/4 := hh.2
      _ ≤ 4*K^3 := by nlinarith [pow_nonneg hK.le 3]
  exact ctxPersStep0_abs_log_of_interval hB hh.1 hhi

end CriticalCollapse.CtxSmall2
