module

public import CriticalCollapse.Proofs.RiEps.GammaMixedSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU (RIEOPEN-CLOSE §§2.2, 3.3–3.7): all nine
positive-order scalar source jets have the normalized weights required
by the actual Bondi conversion. The two higher-u rows come from HU;
the first-u and outgoing rows are the intrinsic displayed estimates.
Every mixed-derivative interchange is proved at finite C3 regularity. -/
theorem scalar_normalized_mixedJets
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 3 f D) {p : ℝ × ℝ} (hp : p ∈ D)
    {B U V X s : ℝ} (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V)
    (hVU : V ≤ U) (hX : 1 ≤ X) (hs : 0 ≤ s)
    (hv : |partialV D f p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)))
    (hvv : |partialV D (partialV D f) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V)
    (hvvv : |partialV D (partialV D (partialV D f)) p| ≤
      B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/V^2)
    (hu : |partialU D f p| ≤ B/U)
    (huv : |partialU D (partialV D f) p| ≤ B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/U)
    (huvv : |partialU D (partialV D (partialV D f)) p| ≤
      B*(U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2))/(U*V))
    (huu : |partialU D (partialU D f) p| ≤ B/U^2*X^(1/2:ℝ))
    (huuv : |partialU D (partialU D (partialV D f)) p| ≤ B/(U^2*V)*X^(1/2:ℝ))
    (huuu : |partialU D (partialU D (partialU D f)) p| ≤ B/U^3*X^(3/2:ℝ)) :
    ∀ a j : ℕ, a+j ≤ 3 → 0 < a+j →
      |((partialV D)^[a] ((partialU D)^[j] f)) p| ≤
        B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a := by
  let w := U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  have hw2 : w^2 = 1/(U*V) := halfPowerScale_sq hU hV
  have hw : w ≤ 1/V := by
    have H : w^2 ≤ (1/V)^2 := by
      rw [hw2]
      have Hden : V^2 ≤ U*V := by nlinarith only [mul_le_mul_of_nonneg_right hVU hV.le]
      calc
        _ ≤ 1/V^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) Hden
        _ = _ := by ring
    nlinarith only [H,hw0,show 0 ≤ 1/V by positivity]
  have hpow (j : ℕ) : 1 ≤ X^(s+(j:ℝ)) :=
    Real.one_le_rpow hX (by positivity)
  have hhalf : X^(1/2:ℝ) ≤ X^(s+2) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hs])
  have hthree : X^(3/2:ℝ) ≤ X^(s+3) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hs])
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by norm_num)
  have hfU2 : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU hf hD
  have hfV2 : ContDiffOn ℝ 2 (partialV D f) D := contDiffOn_partialV hf hD
  have hswap : EqOn (partialV D (partialU D f)) (partialU D (partialV D f)) D :=
    fun q hq => (partialU_partialV_comm hf2 hD hq (hclosure hq)).symm
  have hswapUU : partialV D (partialU D (partialU D f)) p =
      partialU D (partialU D (partialV D f)) p := by
    rw [← partialU_partialV_comm hfU2 hD hp (hclosure hp),partialU_congr hswap hp]
  have hswapVV : partialV D (partialV D (partialU D f)) p =
      partialU D (partialV D (partialV D f)) p := by
    rw [partialV_congr hswap hp,← partialU_partialV_comm hfV2 hD hp (hclosure hp)]
  have hfinish (a j : ℕ) :
      B/(U^j*V^a) ≤ B*(U^(-(j:ℝ))*X^(s+(j:ℝ)))/V^a := by
    rw [Real.rpow_neg hU.le,Real.rpow_natCast]
    have H := le_mul_of_one_le_right (show 0 ≤ B/(U^j*V^a) by positivity) (hpow j)
    convert H using 1; ring
  intro a j haj hpos
  have ha : a ≤ 3 := by omega
  interval_cases a
  · have hj : j ≤ 3 := by omega
    interval_cases j
    · omega
    · have Hf := hfinish 0 1
      norm_num at Hf
      simpa only [Function.iterate_zero_apply,Function.iterate_one,pow_one,
        Nat.cast_one,pow_zero,Real.rpow_zero,one_mul,div_one] using hu.trans Hf
    · change |partialU D (partialU D f) p| ≤ _
      have HH := huu.trans (mul_le_mul_of_nonneg_left hhalf (by positivity))
      convert HH using 1; norm_num; ring
    · change |partialU D (partialU D (partialU D f)) p| ≤ _
      have HH := huuu.trans (mul_le_mul_of_nonneg_left hthree (by positivity))
      convert HH using 1; norm_num; ring
  · have hj : j ≤ 2 := by omega
    interval_cases j
    · change |partialV D f p| ≤ _
      apply (hv.trans (mul_le_mul_of_nonneg_left hw hB)).trans
      convert hfinish 1 0 using 1; norm_num; ring
    · change |partialV D (partialU D f) p| ≤ _
      rw [hswap hp]
      have HH : |partialU D (partialV D f) p| ≤ B/(U*V) := by
        calc
          _ ≤ B*w/U := huv
          _ ≤ B*(1/V)/U := by gcongr
          _ = _ := by ring
      have Hf := hfinish 1 1
      norm_num at Hf
      simpa only [Nat.cast_zero,Nat.cast_one,neg_zero,Real.rpow_zero,one_mul,add_zero,pow_one] using HH.trans Hf
    · change |partialV D (partialU D (partialU D f)) p| ≤ _
      rw [hswapUU]
      have HH := huuv.trans (mul_le_mul_of_nonneg_left hhalf (by positivity))
      convert HH using 1; norm_num; ring
  · have hj : j ≤ 1 := by omega
    interval_cases j
    · change |partialV D (partialV D f) p| ≤ _
      have HH : |partialV D (partialV D f) p| ≤ B/V^2 := by
        calc
          _ ≤ B*w/V := hvv
          _ ≤ B*(1/V)/V := by gcongr
          _ = _ := by ring
      have Hf := hfinish 2 0
      norm_num at Hf
      simpa only [Nat.cast_zero,Nat.cast_one,neg_zero,Real.rpow_zero,one_mul,add_zero,pow_one] using HH.trans Hf
    · change |partialV D (partialV D (partialU D f)) p| ≤ _
      rw [hswapVV]
      have HH : |partialU D (partialV D (partialV D f)) p| ≤ B/(U*V^2) := by
        calc
          _ ≤ B*w/(U*V) := huvv
          _ ≤ B*(1/V)/(U*V) := by gcongr
          _ = _ := by ring
      have Hf := hfinish 2 1
      norm_num at Hf
      simpa only [Nat.cast_zero,Nat.cast_one,neg_zero,Real.rpow_zero,one_mul,add_zero,pow_one] using HH.trans Hf
  · have hj : j = 0 := by omega
    subst j
    change |partialV D (partialV D (partialV D f)) p| ≤ _
    have HH : |partialV D (partialV D (partialV D f)) p| ≤ B/V^3 := by
      calc
        _ ≤ B*w/V^2 := hvvv
        _ ≤ B*(1/V)/V^2 := by gcongr
        _ = _ := by ring
    have Hf := hfinish 3 0
    norm_num at Hf
    simpa only [Nat.cast_zero,Nat.cast_one,neg_zero,Real.rpow_zero,one_mul,add_zero,pow_one] using HH.trans Hf

end CriticalCollapse.RiEps
