module

public import CriticalCollapse.Proofs.Prio12.FirstStripClosedCurveLapseData
public import CriticalCollapse.Proofs.EpsChainB.FirstStripClippedInitial
public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight

@[expose] public section

namespace CriticalCollapse.Prio12
open Set NCData Elem EpsChainB

/-- RR-64-B1, RR64B-CLOSE §3.1. The physical matching traces on the
clipped Region I give the flux and lapse inputs on the ambient mixed
solution, including at the outgoing endpoint. -/
theorem rr64b1_sweepCurveOfPhysicalRows
    {n c Λ C A : ℝ} (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n)) (hΛ : Λ < 0)
    (hC : 0 < C)
    (hAC : let M := C+Real.sqrt (max 1 (|Λ|^2))
      max C (max C (8*M*(1+M)^2+M*(2+M))) ≤ A) :
    ∃ U > 0, ∃ E > 0, ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0:ℝ) E,
      let t := uEps eps
      let d := cEps c eps
      let β := 2-alphaC d
      let I := regionIEps uIn t c Λ eps
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ I → I ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn t,
        let z := (u,vCurve d Λ u)
        z ∈ I ∧ 0 ≤ r z ∧ |r z-(|u|-|z.2|)/2| ≤ C*|u|^3 ∧
        |partialU I r z+1/2| ≤ C*|u|^2 ∧ |partialV I r z-1/2| ≤ C*|u|^β ∧
        |partialV I φ z-GarfExact.phiV d z| ≤ C*|u|^(1-alphaC d) ∧
        |Real.log (Ω z/partialV I r z) -
          (Real.log 2-2*d^2*Real.log (4*Real.sqrt (|z.2|/|u|)))| ≤ C*|u|^β) →
      ∀ u ∈ Icc uIn t,
        let z := (u,vCurve d Λ u)
        let ν := partialV D r z
        let γ := Model2.renormLapse D Ω r z
        let Θ := Model2.renormDvPhi D r φ z
        1/4 ≤ ν ∧ |r z-(z.2-u)/2| ≤ A*|u|^3 ∧
        |partialU D r z+1/2| ≤ A*|u|^2 ∧ |ν-1/2| ≤ A*|u|^β ∧
        abs (Θ^2*ν-d^2/|z.2|) ≤ A*(|u|^β*|z.2|^(-1:ℝ)) ∧
        |Real.log (γ/(4*|Λ|⁻¹*|u|^(-alphaC d)))| ≤ A*|u|^β := by
  obtain ⟨E,hE,_,HW⟩ := firstStrip_perturbedIndexWindow n hn
  have hn₀ : 0 < n := by linarith
  let τ := min 1 (1/(4*C))
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  let U := τ^(2*n)
  refine ⟨U,Real.rpow_pos_of_pos hτ _,E,hE,?_⟩
  intro uIn hu eps he t d β I D Ω r φ hI hID hSol hRows u hu' z ν γ Θ
  obtain ⟨ha,ha₁,_,hm,_⟩ := HW c hc eps ⟨he.1.le,he.2.le⟩
  have hd₂ : 0 < d^2 := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hGap : (2*n)⁻¹ ≤ 1-d^2 := by
    have hh := (div_le_iff₀ (show 0 < 2*(1-d^2) by linarith)).mp hm
    exact (inv_le_iff_one_le_mul₀ (show 0 < 2*n by positivity)).mpr (by nlinarith only [hh])
  have hβeq : β = (1-d^2)*(d^2+2) := by dsimp [β,alphaC]; ring
  have hβ : (2*n)⁻¹ ≤ β := by
    rw [hβeq]
    nlinarith only [hGap, mul_nonneg (sub_nonneg.mpr ha₁.le) hd₂.le]
  have hu₀ := hu'.2.trans_lt (uEps_neg he.1)
  have huAbs : |u| ≤ U := by
    rw [abs_of_neg hu₀]
    exact neg_le.mp (hu.1.trans hu'.1)
  have hu₁ := huAbs.trans (Real.rpow_le_one hτ.le (min_le_left _ _) (by positivity))
  have hPow : |u|^β ≤ τ := calc
    _ ≤ |u|^((2*n)⁻¹) := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu₀.ne) hu₁ hβ
    _ ≤ U^((2*n)⁻¹) := Real.rpow_le_rpow (abs_nonneg _) huAbs (by positivity)
    _ = τ := by dsimp only [U]; rw [← Real.rpow_mul hτ.le,mul_inv_cancel₀ (by positivity),Real.rpow_one]
  have hSmall : C*|u|^β ≤ 1/4 := calc
    _ ≤ C*(1/(4*C)) := mul_le_mul_of_nonneg_left (hPow.trans (min_le_right _ _)) hC.le
    _ = 1/4 := by field_simp
  obtain ⟨hz,hr₀,hR,hU,hV,hφ,hL⟩ := hRows u hu'
  have hrD := hSol.2.2.2.1.differentiableOn (by norm_num) z (hID hz)
  have hDu := Model2.partialU_subset hID hI hz hrD
  have hDv := Model2.partialV_subset hID hI hz hrD
  have hzuv : u ≤ z.2 := hz.2.2.1
  obtain ⟨hTheta,hLog,hRadius⟩ :=
    rr64b1_closedCurveLapseData (eps := eps) (c := c) (C := C) (B := C) hΛ hu₀ hu₁ hC.le
      (firstStrip_curveCoefficient_uniform hΛ ha).2 ha ha₁.le hID hI hSol hz hzuv hr₀
      hR hV hSmall hφ hL
  have hCA : C ≤ A := (le_max_left _ _).trans hAC
  refine ⟨?_,hRadius.trans (mul_le_mul_of_nonneg_right hAC (by positivity)),?_,?_,
    hTheta.trans (mul_le_mul_of_nonneg_right hAC (by positivity)),
    hLog.trans (mul_le_mul_of_nonneg_right hAC (by positivity))⟩
  · change 1/4 ≤ partialV D r z
    rw [← hDv]
    linarith only [(abs_le.mp (hV.trans hSmall)).1]
  · rw [← hDu]
    exact hU.trans (mul_le_mul_of_nonneg_right hCA (by positivity))
  · change |partialV D r z-1/2| ≤ _
    rw [← hDv]
    exact hV.trans (mul_le_mul_of_nonneg_right hCA (by positivity))

end CriticalCollapse.Prio12
