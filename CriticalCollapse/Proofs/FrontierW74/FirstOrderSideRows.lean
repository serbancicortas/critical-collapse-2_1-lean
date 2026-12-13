module

public import CriticalCollapse.Proofs.FrontierW74.OpenSideChart
public import CriticalCollapse.Proofs.FrontierW74.LabelWeights

@[expose] public section

namespace CriticalCollapse.FrontierW74

open Set

/-- Graph node RR-64-B2-SIDES (RR-64-B-C23 §§2–3). On the open
restriction of the corrected B1 chart, the corrected B1 rows give
the first-order rows needed in the original power weights of the
fibre integration. -/
theorem rr64b2Sides_firstOrderFromCorrectedB1 {N Cr Cu H C B : ℝ}
    (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) (hH : 0 ≤ H) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hN : 3 ≤ N) :
    ∃ M ≥ 1, ∀ {T O : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
      {m d b v V : ℝ},
    IsOpen O → 3 ≤ m → m ≤ N → |d| ≤ 1 → b < 0 →
    |v| ≤ 2*|V| → |V| ≤ 2*|v| →
    let A := T ∩ O
    let a := d^2
    let α := a*(a+1)
    let W := |v|
    let Y := |V|
    let L := fun q => Real.log (Ω q)
    ∀ t : ℝ, (t,V) ∈ A → t < 0 → |t| ≤ 1 →
    let p := (t,V)
    let X := |t|
    X/4 ≤ r p →
    |r p-X/2| ≤ Cr*X^(a+2) →
    |partialU T r p+1/2| ≤ Cu*X^2 →
    0 ≤ partialV T r p → partialV T r p ≤ H*(X^(a+2)+Y^(2*m-1)) →
    0 ≤ Ω p → Ω p ≤ H*X^a →
    |partialU T φ p-d/X| ≤ C*X^(1-α) →
    |partialV T φ p| ≤ B*(Y^(m-1)*X^(-(1/2):ℝ)+X^(a+1)) →
    |partialU T (partialV T φ) p| ≤ B*(Y^(m-1)*X^(-(3/2):ℝ)+X^a) →
    |partialU T L p| ≤ C*X^(-1:ℝ) →
    |partialV T L p|+|partialV T L (b,V)| ≤ B*(X^(a+1)+Y^(m-1)*|b|^(-(1/2):ℝ)) →
    X/4 ≤ r p ∧ |r p| ≤ M*X ∧ |r p-X/2| ≤ M*X^(a+2) ∧
    |Ω p| ≤ M*X^a ∧ |partialU A r p| ≤ M ∧ |partialU A L p| ≤ M*X⁻¹ ∧
    |partialV A r p| ≤ M*(X^(a+2)+W^(2*m-1)) ∧
    |partialU A φ p| ≤ M*X⁻¹ ∧ |partialU A φ p-d/X| ≤ M*X^(1-α) ∧
    |partialV A φ p| ≤ M*(W^(m-1)*X^(-(1/2):ℝ)+X^(a+1)) ∧
    |partialU A (partialV A φ) p| ≤ M*(W^(m-1)*X^(-(3/2):ℝ)+X^a) ∧
    |partialV A L p| ≤ M*(X^(a+1)+W^(m-1)*|b|^(-(1/2):ℝ)) := by
  let E := (2:ℝ)^(2*N)
  have hE : 1 ≤ E := Real.one_le_rpow (by norm_num) (by linarith only [hN])
  have hHE := le_mul_of_one_le_right hH hE
  have hBE := le_mul_of_one_le_right hB hE
  let M := 2+Cr+Cu+H*E+C+B*E
  have M1 : 1 ≤ M := by dsimp only [M]; linarith only [hCr,hCu,hH,hHE,hC,hB,hBE]
  have MCr' : Cr+1/2 ≤ M := by dsimp only [M]; linarith only [hCu,hH,hHE,hC,hB,hBE]
  have MCr : Cr ≤ M := by dsimp only [M]; linarith only [hCu,hH,hHE,hC,hB,hBE]
  have MCu : Cu+1/2 ≤ M := by dsimp only [M]; linarith only [hCr,hH,hHE,hC,hB,hBE]
  have MH : H*E ≤ M := by dsimp only [M]; linarith only [hCr,hCu,hC,hB,hBE]
  have MC : C+1 ≤ M := by dsimp only [M]; linarith only [hCr,hCu,hH,hHE,hB,hBE]
  have MB : B*E ≤ M := by dsimp only [M]; linarith only [hCr,hCu,hH,hHE,hC]
  refine ⟨M,M1,?_⟩
  intro T O Ω r φ m d b v V hO hm hmn hd _ hVW hWV A a α W Y L
    t hp ht ht₁ p X hrLo hr hru hrv₀ hrv hΩ₀ hΩ hpu hpv hpuv hLu hLv
  have hX : 0 < X := abs_pos.mpr ht.ne
  have ha₀ : 0 ≤ a := sq_nonneg d
  have ha₁ : a ≤ 1 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1+|d| by positivity)
    dsimp only [a]
    nlinarith only [sq_abs d,hprod]
  have hα : α ≤ 2 := by
    dsimp only [α]
    calc
      a*(a+1) ≤ (1:ℝ)*(a+1) := mul_le_mul_of_nonneg_right ha₁ (by positivity)
      _ ≤ 2 := by linarith only [ha₁]
  have hx₂ : X^(a+2) ≤ X^((2:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hX ht₁ (by linarith only [ha₀])
  have hSQ : X^2 ≤ X := by
    have hprod : 0 ≤ X*(1-X) := mul_nonneg hX.le (sub_nonneg.mpr ht₁)
    nlinarith only [hprod]
  have hXerr : Cr*X^(a+2) ≤ Cr*X :=
    mul_le_mul_of_nonneg_left (hx₂.trans (by simpa only [Real.rpow_two] using hSQ)) hCr
  have hrAbs := abs_le.mp (hr.trans hXerr)
  have hrHi : |r p| ≤ M*X := by
    rw [abs_of_nonneg ((by positivity : 0 ≤ X/4).trans hrLo)]
    exact (show r p ≤ (Cr+1/2)*X by linarith only [hrAbs.2]).trans
      (mul_le_mul_of_nonneg_right MCr' hX.le)
  have hu (f : ℝ × ℝ → ℝ) : partialU A f p = partialU T f p :=
    (Ria279.partials_inter_open6 hO hp.2 f).1
  have hv (f : ℝ × ℝ → ℝ) : partialV A f p = partialV T f p :=
    (Ria279.partials_inter_open6 hO hp.2 f).2
  have hCon : EqOn (partialV A φ) (partialV T φ) A :=
    fun _ hq => (Ria279.partials_inter_open6 hO hq.2 φ).2
  have huv : partialU A (partialV A φ) p = partialU T (partialV T φ) p := by
    rw [DoubleNull.partialU_congr hCon hp,hu]
  rw [hu r,hu L,hv r,hu φ,hv φ,huv,hv L,abs_of_nonneg hΩ₀,abs_of_nonneg hrv₀]
  have hpow := rr64b2Sides_compareLabelPowers (n := N) (abs_nonneg v) (abs_nonneg V) hVW hWV
  have hY₁ := (hpow (m-1) (by linarith only [hm]) (by linarith only [hm,hmn])).2
  have hY₂ := (hpow (2*m-1) (by linarith only [hm]) (by linarith only [hmn])).2
  have scale {K z z' y : ℝ} (hz : 0 ≤ z) (hy : 0 ≤ y) (hK : 0 ≤ K) (hKM : K*E ≤ M)
      (h : z' ≤ E*z) : K*(y+z') ≤ M*(y+z) := by
    calc
      _ ≤ K*(E*y+E*z) := mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hy hE) h) hK
      _ = (K*E)*(y+z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKM (add_nonneg hy hz)
  have scaleRight {K z z' y k : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hk : 0 ≤ k)
      (hK : 0 ≤ K) (hKM : K*E ≤ M) (h : z' ≤ E*z) :
      K*(z'*k+y) ≤ M*(z*k+y) := by
    rw [add_comm (z'*k),add_comm (z*k)]
    refine scale (mul_nonneg hz hk) hy hK hKM ?_
    exact (mul_le_mul_of_nonneg_right h hk).trans_eq (mul_assoc _ _ _)
  have hRu : |partialU T r p| ≤ M := calc
    _ ≤ |partialU T r p+1/2|+|(1/2:ℝ)| := by
      simpa only [← sub_eq_add_neg,add_sub_cancel_right,abs_neg] using
        abs_add_le (partialU T r p+1/2) (-(1/2:ℝ))
    _ ≤ Cu*X^2+|(1/2:ℝ)| := add_le_add_left hru _
    _ ≤ Cu+1/2 := by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
                     exact add_le_add_left (mul_le_of_le_one_right hCu (hSQ.trans ht₁)) _
    _ ≤ _ := MCu
  have hXα : X^(1-α) ≤ X⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hX ht₁ (by linarith only [hα])
  have hφsize : |partialU T φ p| ≤ M*X⁻¹ := calc
    _ ≤ |partialU T φ p-d/X|+|d/X| := by
      simpa only [sub_add_cancel] using abs_add_le (partialU T φ p-d/X) (d/X)
    _ ≤ C*X^(1-α)+|d/X| := add_le_add_left hpu _
    _ ≤ C*X⁻¹+X⁻¹ := by
      rw [abs_div,abs_of_pos hX,div_eq_mul_inv]
      exact add_le_add (mul_le_mul_of_nonneg_left hXα hC)
        (mul_le_of_le_one_left (inv_nonneg.mpr hX.le) hd)
    _ = (C+1)*X⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right MC (by positivity)
  exact ⟨hrLo,hrHi,hr.trans (mul_le_mul_of_nonneg_right MCr (by positivity)),
    hΩ.trans (mul_le_mul_of_nonneg_right (hHE.trans MH) (by positivity)), hRu,
    (hLu.trans_eq (by rw [Real.rpow_neg_one])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [MC]) (by positivity)),
    hrv.trans (scale (by positivity) (by positivity) hH MH hY₂),
    hφsize,hpu.trans (mul_le_mul_of_nonneg_right (by linarith only [MC]) (by positivity)),
    hpv.trans (scaleRight (by positivity) (by positivity) (by positivity) hB MB hY₁),
    hpuv.trans (scaleRight (by positivity) (by positivity) (by positivity) hB MB hY₁),
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hLv).trans
      (scale (by positivity) (by positivity) hB MB
        ((mul_le_mul_of_nonneg_right hY₁ (by positivity)).trans_eq (mul_assoc _ _ _)))⟩

end CriticalCollapse.FrontierW74
