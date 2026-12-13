module

public import CriticalCollapse.Proofs.NonColl.SeamCorrectedC23Bounds
public import CriticalCollapse.Proofs.NonColl.SeamJointTransport

@[expose] public section

namespace CriticalCollapse.NonColl

open Set

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4 and RR-64-B-C23 §1.3).
Apply the complete open-side C23 estimates to a compact positive
coordinate band. The common scalar and lapse derivative bounds
are read in the corrected chart, and the lower radius bound removes
the two square-root weights. The input coefficient is the same on
both open sides. -/
theorem seamC3S1_correctedC23LocalDomination
    {sides : Set (Set (ℝ × ℝ))} {band : Set (ℝ × ℝ)}
    {r φ L : ℝ × ℝ → ℝ} {curveU : ℝ → ℝ}
    {a m C r₀ uLo uHi wLo wHi cLo cHi : ℝ}
    (hC : 0 ≤ C) (hr₀ : 0 < r₀)
    (huLo : 0 < uLo) (hwLo : 0 < wLo) (hcLo : 0 < cLo)
    (hBox : ∀ q ∈ band, |q.1| ∈ Icc uLo uHi ∧ |q.2| ∈ Icc wLo wHi ∧
      |curveU q.2| ∈ Icc cLo cHi ∧ r₀ ≤ r q) :
    (∀ D ∈ sides, ∀ q ∈ D,
      let Dᵤ := partialU D
      let V := partialV D
      let U := |q.1|
      let W := |q.2|
      let T := |curveU q.2|
      |V (V r) q| ≤ C*(U^(2*a+3) + U^(a+2)*W^(m-1)*T^(-(1/2):ℝ) + W^(2*m-2)) ∧
      |Real.sqrt (r q) * V (V φ) q| ≤ C*(W^(m-2) + U^(2*a+5/2)) ∧
      |Dᵤ (V (V φ)) q| ≤ C*(U^(-(3/2):ℝ)*W^(m-2) + U^(2*a+1)) ∧
      |Dᵤ (V L) q| ≤ C*(U^a + W^(m-1)*U^(-(3/2):ℝ)) ∧
      |Dᵤ (Dᵤ (V r)) q| ≤ C*(U^a) ∧
      |Dᵤ (V (V r)) q| ≤ C*(U^(2*a+2) + U^(a+1)*W^(m-1)*T^(-(1/2):ℝ)) ∧
      |Dᵤ (V (V L)) q| ≤ C*(U^(2*a+1) + U^(-(3/2):ℝ)*W^(m-2)) ∧
      |V (V L) q| ≤ C*(U^(2*a+2) + W^(m-2)*T^(-(1/2):ℝ)) ∧
      |V (V (V r)) q| ≤ C*(U^(3*a+4) + U^(a+2)*W^(m-2)*T^(-(1/2):ℝ) + W^(2*m-3)) ∧
      |Real.sqrt (r q) * V (V (V φ)) q| ≤ C*(U^(3*a+7/2) + W^(m-3) + W^(m-2)*T^(-(1/2):ℝ)*U^(a+3/2)) ∧
      |V (V (V L)) q| ≤ C*(U^(3*a+3) + W^(m-2)*T^(-(1/2):ℝ) + W^(m-3)*U^(-(1/2):ℝ)) ∧
      |V (V (V (V r))) q| ≤ C*(U^(4*a+5) + U^(a+2)*W^(m-2)*T^(-(1/2):ℝ) + W^(m-3))) →
    ∃ M ≥ 0, ∀ D ∈ sides, ∀ q ∈ D ∩ band,
      let Dᵤ := partialU D
      let V := partialV D
      |V (V r) q| ≤ M ∧
      |V (V φ) q| ≤ M ∧
      |Dᵤ (V (V φ)) q| ≤ M ∧
      |Dᵤ (V L) q| ≤ M ∧
      |Dᵤ (Dᵤ (V r)) q| ≤ M ∧
      |Dᵤ (V (V r)) q| ≤ M ∧
      |Dᵤ (V (V L)) q| ≤ M ∧
      |V (V L) q| ≤ M ∧
      |V (V (V r)) q| ≤ M ∧
      |V (V (V φ)) q| ≤ M ∧
      |V (V (V L)) q| ≤ M ∧
      |V (V (V (V r))) q| ≤ M := by
  intro hWeighted
  obtain ⟨B,hB,hBound⟩ :=
    seamC3S1_correctedC23WeightsOnCompactBox a m huLo hwLo hcLo
      (uHi := uHi) (wHi := wHi) (cHi := cHi)
  have hCB : 0 ≤ C*B := mul_nonneg hC hB
  have hSqrt₀ : 0 < Real.sqrt r₀ := Real.sqrt_pos.mpr hr₀
  let M := max (C*B) (C*B/Real.sqrt r₀)
  refine ⟨M,hCB.trans (le_max_left _ _),?_⟩
  intro D hD q hq Dᵤ V
  obtain ⟨hu,hw,ht,hr⟩ := hBox q hq.2
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈,b₉,b₁₀,b₁₁,b₁₂⟩ := hBound _ _ _ hu hw ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := hWeighted D hD q hq.1
  have bounded {x w : ℝ} (h : |x| ≤ C*w) (hw : w ≤ B) : |x| ≤ M :=
    (h.trans (mul_le_mul_of_nonneg_left hw hC)).trans (le_max_left _ _)
  have weighted {x w : ℝ} (h : |Real.sqrt (r q)*x| ≤ C*w) (hw : w ≤ B) : |x| ≤ M := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at h
    apply (le_max_right (C*B) (C*B/Real.sqrt r₀)).trans' _
    apply (le_div_iff₀ hSqrt₀).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr) (abs_nonneg x)).trans
      (h.trans (mul_le_mul_of_nonneg_left hw hC))
  exact ⟨bounded h₁ b₁,weighted h₂ b₂,bounded h₃ b₃,bounded h₄ b₄,bounded h₅ b₅,
    bounded h₆ b₆,bounded h₇ b₇,bounded h₈ b₈,bounded h₉ b₉,weighted h₁₀ b₁₀,
    bounded h₁₁ b₁₁,bounded h₁₂ b₁₂⟩

end CriticalCollapse.NonColl
