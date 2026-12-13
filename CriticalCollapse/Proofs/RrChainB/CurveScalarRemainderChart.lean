module

public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets
public import CriticalCollapse.Proofs.RrChainB.CurveScalarChartJets
public import CriticalCollapse.Proofs.RrChainB.CurveRemainderWeight

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- RR-64-A (C4), RR-64A-CLOSE §2.3. The three physical error
jets at the upper endpoint of a closed fibre imply the three chart
remainder bounds and the additional half-power gain at order three. -/
theorem rr64A_chartRemainderAtFibreEndpoint {N B K₀ : ℝ}
    (hN : 1 ≤ N) (hB : 0 ≤ B) (hK₀ : 0 < K₀) :
    ∃ C > 0, ∀ {m : ℝ}, 1 ≤ m → m ≤ N → ∀ {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {u a b k x r : ℝ},
      u < 0 → a < b → b < 0 → |u| ≤ 1 → K₀ ≤ k →
      3/4 ≤ x → x ≤ 1 → 0 ≤ r → r ≤ B*|u| →
      |b| = k*|u|^(x+2) →
      UniqueDiffOn ℝ D → ContDiffOn ℝ 3 f D →
      (∀ v ∈ Icc a b, (u,v) ∈ D) →
      let p := (u,b)
      let X := |u|
      let Y := |b|
      |partialV D f p| ≤ B*X^(x+1)*Y^(-x) →
      |partialV D (partialV D f) p| ≤ B*X^(x+1)*Y^(-x-1) →
      |partialV D (partialV D (partialV D f)) p| ≤ B*X^(x+1)*Y^(-x-2) →
      let V := -Y^(1/(2*m))
      let W := -V
      let J := Icc (-|a|^(1/(2*m))) V
      let F := fun t => f (u,outgoingPowerInverse m t)
      let μ := 5/2-x/2-x^2
      Real.sqrt r*|derivWithin F J V| ≤ C*W^(m-1)*X^μ ∧
      Real.sqrt r*|iteratedDerivWithin 2 F J V| ≤ C*W^(m-2)*X^μ ∧
      Real.sqrt r*|iteratedDerivWithin 3 F J V| ≤ C*W^(m-3)*X^μ ∧
      Real.sqrt r*|iteratedDerivWithin 3 F J V| ≤ C*W^(2*m-3)*X^(-1:ℝ)*X^(1/2:ℝ) := by
  obtain ⟨A,hA,HA⟩ := rr64A_curveScalarErrorChartJets hN hB hK₀
  let C := A*(1+K₀^(-(1/2):ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A ≤ C := le_mul_of_one_le_right hA.le
    (by linarith only [Real.rpow_nonneg hK₀.le (-(1/2):ℝ)])
  refine ⟨C,hC,?_⟩
  intro m hm hmN D f u a b k x r hu hab hb hu1 hk hx hx1 hr hrB hCurve hD hf hFibre p X Y h₁ h₂ h₃ V W J F μ
  have hm0 : 0 < m := by linarith only [hm]
  have hX : 0 < X := abs_pos.mpr hu.ne
  have hY : 0 < Y := abs_pos.mpr hb.ne
  have hW : 0 < W := by dsimp only [W,V]; rw [neg_neg]; positivity
  have hChart : Y = W^(2*m) := by
    dsimp only [W,V]
    rw [neg_neg,← Real.rpow_mul hY.le,one_div_mul_cancel (by positivity : 2*m ≠ 0),
      Real.rpow_one]
  obtain ⟨hJ,_,hJets⟩ := rr64A_physicalChartJets hab hb hm0 hD hf hFibre
  obtain ⟨H₁,H₂,H₃⟩ := hJets V ⟨hJ.le,le_rfl⟩
  have hInverse : outgoingPowerInverse m V = b := rrF1ChDef_powerInverse_left hm0 hb
  rw [hInverse] at H₁ H₂ H₃
  have hRows := HA hm hmN hX hY hW hk hx hx1 hr hrB hCurve hChart h₁ h₂ h₃
  have h1 : Real.sqrt r*|derivWithin F J V| ≤ A*W^(m-1)*X^μ := by rw [H₁]; exact hRows.1
  have h2 : Real.sqrt r*|iteratedDerivWithin 2 F J V| ≤ A*W^(m-2)*X^μ := by
    rw [H₂]; exact hRows.2.1
  have h3 : Real.sqrt r*|iteratedDerivWithin 3 F J V| ≤ A*W^(m-3)*X^μ := by
    rw [H₃]; exact hRows.2.2
  have enlarge {s q : ℝ} (H : s ≤ A*q) (hq : 0 ≤ q) : s ≤ C*q :=
    H.trans (mul_le_mul_of_nonneg_right hAC hq)
  have h3abs : |Real.sqrt r*iteratedDerivWithin 3 F J V| ≤ A*W^(m-(3:ℕ))*X^μ := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [Nat.cast_ofNat] using h3
  have h3Gain := (rr64A_curveRemainderWeight (j := 3) hx hx1 hX hu1 hW (hK₀.trans_le hk)
    hA.le (hChart.symm.trans hCurve) h3abs).2
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at h3Gain
  have hGainCoeff : A*k^(-(1/2):ℝ) ≤ C := calc
    _ ≤ A*K₀^(-(1/2):ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hK₀ hk (by norm_num)) hA.le
    _ ≤ C := by dsimp [C]; nlinarith only [hA]
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_assoc] at h1 ⊢
    exact enlarge h1 (by positivity)
  · rw [mul_assoc] at h2 ⊢
    exact enlarge h2 (by positivity)
  · rw [mul_assoc] at h3 ⊢
    exact enlarge h3 (by positivity)
  · simp only [Nat.cast_ofNat] at h3Gain
    exact h3Gain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hGainCoeff (by positivity)) (by positivity)) (by positivity))

end CriticalCollapse.RrChainB
