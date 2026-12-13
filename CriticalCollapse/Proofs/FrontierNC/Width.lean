module

public import CriticalCollapse.Proofs.NcAsym.Core
public import CriticalCollapse.Proofs.RrChainA.Parameters
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.BdFam.Powers

@[expose] public section
namespace CriticalCollapse.FrontierNC
open Set B0 Elem GammaCe NCData RrChainA Rrx294

/-- Graph node BD-V (P65-BONDI-DIFFS L81–86), with the source seam coefficient.
Both width constants depend only on the fixed parameters n and |Λ|. The
compact-box bound for the coefficient covers the whole interval up to 1/16. -/
theorem bdV (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ KV > 0, ∃ κ₂ > 0,
      ∀ c eps uIn V0 : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      0 < eps → eps ≤ 1 / 16 → uIn ∈ Ico (-U) 0 → uIn ≤ uEps eps → 0 ≤ V0 →
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := b0D uIn
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.radius (uEps eps, V) = D.radius (Eiib299.chartW n (uEps eps, V))) →
      (∀ V ∈ Icc (epsilonVSeam n c Λ eps) 0, V < 0 →
        E.OmegaSq (uEps eps, V) = (2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1)) *
          D.OmegaSq (Eiib299.chartW n (uEps eps, V))) →
      let Veps := epsilonVSeam n c Λ eps
      |Veps| ≤ KV * |uEps eps| ^ (1 / (n : ℝ)) ∧
      |Veps| ^ n ≤ 2 * KV ^ n * |uEps eps| ^ ((c ^ 2 + 2) / 2) ∧
      |Veps| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |uEps eps| ^ (c ^ 2 + 2) ∧
      |tildeV eps (c ^ 2) |uEps eps|
        (fun x => E.OmegaSq (uEps eps, x) /
          partialV E.domain E.radius (uEps eps, x)) Veps| ≤ κ₂ * |Veps| := by
  obtain ⟨U,hU,A,hA,hCoordinate⟩ := RrChainC.tildeVComparability n hn Λ hΛ
  obtain ⟨C,hC,e,_,_,hParameters⟩ := RrChainA.regionIIEpsilonPart2_parameterComparabilities hn hΛ
  obtain ⟨Klo,hKlo,Khi,hKhi,hCoefficient⟩ := rrP_uniformCurveCoefficient hn hΛ
  let KV := max C (Khi ^ (1 / (2 * (n : ℝ))))
  refine ⟨U,hU,KV,hC.trans_le (le_max_left _ _),4*A,by linarith,?_⟩
  intro c eps uIn V0 hc heps he16 huIn hu hV0 D E S hSol hData hr hO Veps
  have hPoint := hCoordinate c eps uIn V0 hc heps (by linarith) huIn hu hV0 D E
    hSol hData hr hO Veps ⟨le_rfl,(rrP_actualVSeamUnit D E heps).1.le⟩
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) := by linarith
  have hc1 : c ^ 2 ≤ 1 := by
    rw [hc]
    exact (div_le_one hden).2 (by linarith)
  have hwidth : |Veps| ≤ KV * |uEps eps| ^ (((cEps c eps)^2+2)/(2*(n : ℝ))) := by
    by_cases he : eps ≤ e
    · exact ((hParameters c eps hc heps he).1.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hc0 : c ≠ 0 := by
        have hsq : 0 < c ^ 2 := hc ▸ div_pos (by linarith) hden
        exact fun hz => by simp [hz] at hsq
      have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith) hc0
      have hK := hCoefficient c eps hc heps.le he16
      change |epsilonVSeam n c Λ eps| ≤ _
      rw [rrP_epsilonVSeam_formula hΛ hce]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow (hKlo.le.trans hK.1) hK.2 (by positivity)).trans
          (le_max_right _ _)) (by positivity)
  obtain ⟨hT,hT1⟩ := BdFam.cutoff_bounds heps
  have hKV : 0 ≤ KV := hC.le.trans (le_max_left _ _)
  have hFirst : |Veps| ≤ KV * |uEps eps| ^ (1 / (n : ℝ)) := by
    refine hwidth.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT hT1.le ?_) hKV)
    rw [show 1 / (n : ℝ) = 2 / (2 * (n : ℝ)) by field_simp]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg (cEps c eps))) hden.le
  have h4 := (NCAsym.uEpsChoiceAsymptotics (show (0 : ℝ) < 2 by norm_num)
    (fun x hx => (NCAsym.uEpsChoice x hx).1)
    (fun x hx => (NCAsym.uEpsChoice x hx).2)).2.2 eps heps
  have h2 : |uEps eps| ^ (-eps) = 2 := by
    apply (pow_left_inj₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
      (by decide : (4 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast hT.le]
    simpa only [Nat.cast_ofNat, show (-eps) * 4 = -4 * eps by ring] using
      h4.trans (by norm_num : (16 : ℝ) = 2 ^ (4 : ℕ))
  have hDelta : c ^ 2 - (cEps c eps) ^ 2 ≤ 2 * eps := by
    unfold cEps
    nlinarith [sq_nonneg eps,
      mul_nonneg (sq_nonneg c) (sq_nonneg eps),
      mul_nonneg (sub_nonneg.mpr hc1) heps.le]
  have hExponent : |uEps eps| ^ (((cEps c eps)^2+2)/2) ≤
      2 * |uEps eps| ^ ((c^2+2)/2) := by
    calc
      _ ≤ |uEps eps| ^ ((c^2+2)/2 + -eps) :=
        Real.rpow_le_rpow_of_exponent_ge hT hT1.le (by linarith)
      _ = _ := by rw [Real.rpow_add hT,h2,mul_comm]
  have hSecond : |Veps| ^ n ≤ 2 * KV ^ n * |uEps eps| ^ ((c^2+2)/2) := by
    have h := pow_le_pow_left₀ (abs_nonneg Veps) hwidth n
    have hCancel : (((cEps c eps)^2+2)/(2*(n : ℝ))) * n =
        ((cEps c eps)^2+2)/2 := by field_simp
    rw [mul_pow,← Real.rpow_mul_natCast hT.le,hCancel] at h
    calc
      _ ≤ KV ^ n * |uEps eps| ^ (((cEps c eps)^2+2)/2) := h
      _ ≤ KV ^ n * (2 * |uEps eps| ^ ((c^2+2)/2)) :=
        mul_le_mul_of_nonneg_left hExponent (by positivity)
      _ = _ := by ring
  refine ⟨hFirst,hSecond,?_,hPoint.2.2.2⟩
  have h := pow_le_pow_left₀ (by positivity) hSecond 2
  rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hT.le] at h
  simpa only [Nat.mul_comm n 2, Nat.cast_ofNat, show (c^2+2)/2*2 = c^2+2 by ring,
    show (2 : ℝ)^2 = 4 by norm_num] using h

end CriticalCollapse.FrontierNC
