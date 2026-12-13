module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapSublevels

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData Elem

/-- RR-64-B1 (RII-MAIN-GAPS §6.3, BS3), at the actual real perturbed
parameter. The A4 sublevel forces the outgoing radius slope to be at
least one quarter before A3 is used. The two normalized sublevels then
give the physical A3 and A4 assumptions on the same point. -/
theorem firstStrip_bootstrapCoefficientSublevels (n c Λ : ℝ) (hn : 4 ≤ n)
    (hc : c^2 = 1-1/(2*n)) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, ∀ eps ∈ Ioo (0:ℝ) E, ∀ uIn ∈ Ico (-U) 0,
      let d := cEps c eps
      let a := d^2
      let β := 2-alphaC d
      let t := uEps eps
      ∀ p ∈ {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t},
      ∀ Ω ν : ℝ,
      let W := (|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹
      let B := 1+|p.1|^(a+2)*|p.2|^(-a)
      |p.1|^(-β/2)*W⁻¹*|Ω/max ν (1/8)-gammaA d Λ p| ≤ 1 →
      |p.1|^(-β/2)*B⁻¹*|ν-dvRA d Λ p| ≤ 1 →
      1/4 ≤ ν ∧ max ν (1/8) = ν ∧
      |Ω/ν-gammaA d Λ p| ≤ |p.1|^(β/2)*W ∧
      |ν-dvRA d Λ p| ≤ |p.1|^(β/2)*B := by
  obtain ⟨E,hE,_,HE⟩ := firstStrip_perturbedIndexWindow n hn
  have hn₀ : 0 < n := by linarith
  have hΛ₀ := abs_pos.mpr hΛ.ne
  let τ := min (1/4:ℝ) (|Λ|/192)
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  let U := τ^(2*n)
  refine ⟨U,Real.rpow_pos_of_pos hτ _,E,hE,?_⟩
  intro eps he uIn hu d a β t p hp Ω ν W B hA3 hA4
  obtain ⟨ha,ha₁,_,hm,_⟩ := HE c hc eps ⟨he.1.le,he.2.le⟩
  change 3/4 ≤ a at ha
  change a < 1 at ha₁
  change 1/(2*(1-a)) ≤ n at hm
  have ha₀ : 0 < a := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have ht := uEps_neg he.1
  have hpU : p.1 < 0 := hp.1.2.1.trans_lt ht
  have hpV : p.2 < 0 := hp.2.trans_lt (vCurveEps_neg c Λ eps t hΛ (sq_pos_iff.mp ha₀) ht)
  have hX := abs_pos.mpr hpU.ne
  have hY := abs_pos.mpr hpV.ne
  have hXU : |p.1| ≤ U := by
    rw [abs_of_neg hpU]
    exact neg_le.mp (hu.1.trans hp.1.1)
  have hGap : (2*n)⁻¹ ≤ 1-a := by
    have h := (div_le_iff₀ (show 0 < 2*(1-a) by positivity)).mp hm
    exact (inv_le_iff_one_le_mul₀ (show 0 < 2*n by positivity)).mpr (by nlinarith only [h])
  have hβ : (2*n)⁻¹ ≤ β/2 := by
    rw [show β = (1-a)*(a+2) by dsimp [β,a,alphaC]; ring]
    nlinarith only [hGap,mul_nonneg (sub_nonneg.mpr ha₁.le) ha₀.le]
  have hτ₁ : τ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hs : |p.1|^(β/2) ≤ τ := calc
    _ ≤ |p.1|^((2*n)⁻¹) := Real.rpow_le_rpow_of_exponent_ge hX
      (hXU.trans (Real.rpow_le_one hτ.le hτ₁ (by positivity))) hβ
    _ ≤ U^((2*n)⁻¹) := Real.rpow_le_rpow hX.le hXU (by positivity)
    _ = τ := by dsimp only [U]; rw [← Real.rpow_mul hτ.le,mul_inv_cancel₀ (by positivity),Real.rpow_one]
  let z := |p.1|^(a+2)*|p.2|^(-a)
  let k := (1/2:ℝ)*(4:ℝ)^(-2*a-1/2)*(|Λ|/(a+2))
  have hCoef : (1/32:ℝ) ≤ (4:ℝ)^(-2*a-1/2) := calc
    _ = (4:ℝ)^(-(5/2):ℝ) := by
      rw [Real.rpow_neg (by norm_num),show (5/2:ℝ) = 1/2+2 by norm_num,
        Real.rpow_add (by norm_num),Real.rpow_two,← Real.sqrt_eq_rpow]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hK : |Λ|/192 ≤ k := calc
    _ = (1/2:ℝ)*(1/32)*(|Λ|/3) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hCoef (by norm_num))
      (div_le_div_of_nonneg_left hΛ₀.le (by positivity) (by linarith)) (by positivity) (by positivity)
  have hB : 0 < B := by dsimp [B]; positivity
  have hW : 0 < W := inv_pos.mpr (by positivity)
  have H4 : |ν-dvRA d Λ p| ≤ |p.1|^(β/2)*B := by
    rw [neg_div] at hA4
    simpa only [one_mul] using (RiiOwnerA.normalized_source_bound_iff hX hB).mp hA4
  have hApprox : dvRA d Λ p = 1/2+k*z := by simp only [dvRA,k,z,a]; ring
  have hν : 1/4 ≤ ν := by
    rw [hApprox] at H4
    have hh := (abs_le.mp H4).1
    change -(|p.1|^(β/2)*(1+z)) ≤ ν-(1/2+k*z) at hh
    have hsz := mul_le_mul_of_nonneg_right ((hs.trans (min_le_right _ _)).trans hK)
      (show 0 ≤ z by dsimp [z]; positivity)
    nlinarith only [hh,hsz,hs.trans (min_le_left _ _)]
  have hMax : max ν (1/8) = ν := max_eq_left ((by norm_num : (1/8:ℝ) ≤ 1/4).trans hν)
  rw [neg_div,hMax] at hA3
  have H3 := (RiiOwnerA.normalized_source_bound_iff hX hW).mp hA3
  exact ⟨hν,hMax,by simpa only [one_mul] using H3,H4⟩

end CriticalCollapse.EpsChainB
