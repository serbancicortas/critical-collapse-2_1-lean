module

public import CriticalCollapse.Proofs.Remainder.JetLipschitz

@[expose] public section
namespace CriticalCollapse.Remainder

/-- The normalized incoming coefficient and commuted scalar source
in EXTE-CLOSE §5.1. Coordinates are r/x, r_u, r_V/(xt), r_uV/t,
r_VV/(xt²), phi_V/t, the background phi_VV/t², and x phi_u.
The wave equation substitutes phi_uV=-(a phi_V+b phi_u)/2.
The seventh coordinate is unused by this map and is shared between
both jets; no second-scalar difference is assumed in its source bound. -/
noncomputable def scalarTransportJetMap (z : Fin 8 → ℝ) : Fin 2 → ℝ :=
  ![z 1/z 0,
    -(z 3/z 0-z 1*z 2/(z 0)^2)*z 5-
      (z 4/z 0-(z 2)^2/(z 0)^2)*z 7+
      (z 2/z 0)*((z 1/z 0)*z 5+(z 2/z 0)*z 7)/2]

/-- EXT-D2, EXTE-CLOSE §5.1: the entire once-commuted scalar
source is bounded by the first-order errors and the second radius
error. Every quotient and coefficient derivative is included. The
coefficient precedes both jets, epsilon and the common error size. -/
theorem scalar_commuted_source_bound {C M : ℝ} (hC : 0 < C) (hM : 0 ≤ M) :
    ∃ K > 0, ∀ z zE : Fin 8 → ℝ,
      (∀ i, |z i| ≤ C) → (∀ i, |zE i| ≤ C) →
      C⁻¹ ≤ z 0 → C⁻¹ ≤ zE 0 →
      ∀ ε w : ℝ, ε ∈ Set.Icc (0:ℝ) 1 → ε ≤ w →
      (∀ i, |zE i-z i| ≤ M*w) →
      |scalarTransportJetMap zE 1-(1-ε)*scalarTransportJetMap z 1-
        (1-ε)*(scalarTransportJetMap zE 0-scalarTransportJetMap z 0)*z 6| ≤ K*w := by
  have hSmooth : ContDiffOn ℝ 1 scalarTransportJetMap
      {z : Fin 8 → ℝ | ∀ i ∈ ({0} : Finset (Fin 8)), 0 < z i} := by
    intro z hz
    have h0 : z 0 ≠ 0 := (hz 0 (by simp)).ne'
    have hc (i : Fin 8) : ContDiffWithinAt ℝ 1
        (fun w : Fin 8 → ℝ => w i) {z | ∀ i ∈ ({0} : Finset (Fin 8)), 0 < z i} z :=
      (contDiff_apply ℝ ℝ i).contDiffWithinAt
    have ha := (hc 1).div (hc 0) h0
    have hb := (hc 2).div (hc 0) h0
    have haV := ((hc 3).div (hc 0) h0).sub
      (((hc 1).mul (hc 2)).div ((hc 0).pow 2) (pow_ne_zero _ h0))
    have hbV := ((hc 4).div (hc 0) h0).sub
      (((hc 2).pow 2).div ((hc 0).pow 2) (pow_ne_zero _ h0))
    apply contDiffWithinAt_pi.mpr
    intro j
    fin_cases j <;> dsimp [scalarTransportJetMap]
    · exact ha
    · exact (((haV.neg).mul (hc 5)).sub (hbV.mul (hc 7))).add
        ((hb.mul ((ha.mul (hc 5)).add (hb.mul (hc 7)))).div_const 2)
  obtain ⟨B,hB,H⟩ := positive_jet_lipschitz hC ({0} : Finset (Fin 8))
    scalarTransportJetMap hSmooth
  let K := B*(M+1+M*C)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro z zE hz hzE hz0 hzE0 ε w hε hεw hdiff
  have hw : 0 ≤ w := hε.1.trans hεw
  have pos {v : Fin 8 → ℝ} (hv : C⁻¹ ≤ v 0) : ∀ i ∈ ({0} : Finset (Fin 8)), C⁻¹ ≤ v i := by
    intro i hi
    simp only [Finset.mem_singleton] at hi
    simpa only [hi] using hv
  obtain ⟨hval,hd⟩ := H z zE hz hzE (pos hz0) (pos hzE0) (M*w) (mul_nonneg hM hw) hdiff
  have htheta : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith only [hε.2])]; linarith only [hε.1]
  have hH : |scalarTransportJetMap zE 1-(1-ε)*scalarTransportJetMap z 1| ≤ B*(M+1)*w := by
    have heq : scalarTransportJetMap zE 1-(1-ε)*scalarTransportJetMap z 1 =
        (scalarTransportJetMap zE 1-scalarTransportJetMap z 1)+ε*scalarTransportJetMap z 1 := by ring
    rw [heq]
    have hh := abs_add_le (scalarTransportJetMap zE 1-scalarTransportJetMap z 1)
      (ε*scalarTransportJetMap z 1)
    have he : |ε*scalarTransportJetMap z 1| ≤ w*B := by
      rw [abs_mul,abs_of_nonneg hε.1]
      exact mul_le_mul hεw (hval 1) (abs_nonneg _) hw
    nlinarith only [hh,hd 1,he]
  have hA : |(1-ε)*(scalarTransportJetMap zE 0-scalarTransportJetMap z 0)*z 6| ≤ B*M*C*w := by
    rw [abs_mul,abs_mul]
    have H1 := mul_le_mul htheta (hd 0) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    have H2 := mul_le_mul H1 (hz 6) (abs_nonneg _) (by positivity : 0 ≤ 1*(B*(M*w)))
    nlinarith only [H2]
  have ht := abs_sub (scalarTransportJetMap zE 1-(1-ε)*scalarTransportJetMap z 1)
    ((1-ε)*(scalarTransportJetMap zE 0-scalarTransportJetMap z 0)*z 6)
  dsimp only [K]
  nlinarith only [ht,hH,hA]

end CriticalCollapse.Remainder
