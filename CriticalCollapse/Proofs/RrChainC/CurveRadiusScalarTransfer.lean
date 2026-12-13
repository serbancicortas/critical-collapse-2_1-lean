module

public import CriticalCollapse.Proofs.RrChainC.CurveJetTransfer

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set RrChainB

/-- RR-F1-T2 (RR-F1-DOWNSTREAM L.179–182). A matching-curve
radius or scalar jet with successive negative-side powers retains all
three weights in the corrected chart. The third-order correction is
one power better than the third-order estimate, and the source jet
keeps its exact factor. Specialize q to 2 n_eps for radius and n_eps
for scalar, absorbing the pointwise inverse square root of radius into K. -/
theorem rrF1T2_curveRadiusScalarTransfer {S : Set ℝ} {H f : ℝ → ℝ} {V q K B : ℝ}
    (hS : UniqueDiffOn ℝ S) (hH : ContDiffOn ℝ 2 H S) (hf : ContDiffOn ℝ 3 f S)
    (hV : V ∈ S) (hW : 0 < |V|) (hW1 : |V| ≤ 1)
    (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hH0 : |H V| ≤ Real.log 2)
    (hH1 : |derivWithin H S V| ≤ B)
    (hH2 : |derivWithin (derivWithin H S) S V| ≤ B / |V|)
    (h₁ : |derivWithin f S V| ≤ K*|V|^(q-1))
    (h₂ : |derivWithin (derivWithin f S) S V| ≤ K*|V|^(q-2))
    (h₃ : |derivWithin (derivWithin (derivWithin f S) S) S V| ≤ K*|V|^(q-3)) :
    |hatDerivative H S f V| ≤ 2*K*|V|^(q-1) ∧
    |hatDerivative H S (hatDerivative H S f) V| ≤ 4*(1+B)*K*|V|^(q-2) ∧
    |hatDerivative H S (hatDerivative H S (hatDerivative H S f)) V -
      Real.exp (-3*H V)*derivWithin (derivWithin (derivWithin f S) S) S V| ≤
      8*(1+4*B+2*B^2)*K*|V|^(q-2) ∧
    |hatDerivative H S (hatDerivative H S (hatDerivative H S f)) V| ≤
      8*(2+4*B+2*B^2)*K*|V|^(q-3) := by
  let W := |V|
  let raw := derivWithin (derivWithin (derivWithin f S) S) S V
  let jet := hatDerivative H S (hatDerivative H S (hatDerivative H S f)) V
  let J := Real.exp (-3*H V)
  obtain ⟨hFirst,hSecond,hCorrection⟩ := rrF1T2_curveLapseTransfer
    (G := raw) hS hH hf hV hW hW1 hK hB hH0 hH1 hH2 h₁ h₂
    (by simp only [raw,sub_self,abs_zero]; positivity)
  refine ⟨hFirst,hSecond,hCorrection,?_⟩
  change |jet| ≤ _
  have hJ : J ≤ 8 := by
    apply (Real.exp_le_exp.mpr (show -3*H V ≤ 3*Real.log 2 by
      linarith only [(abs_le.mp hH0).1])).trans_eq
    rw [show 3*Real.log 2 = Real.log 2 + (Real.log 2 + Real.log 2) by ring]
    simp only [Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    norm_num
  have hSource : |J*raw| ≤ 8*K*W^(q-3) := by
    rw [abs_mul,abs_of_pos (Real.exp_pos (-3*H V)),mul_assoc]
    exact mul_le_mul hJ h₃ (abs_nonneg _) (by norm_num)
  have hPowers : W^(q-2) ≤ W^(q-3) :=
    Real.rpow_le_rpow_of_exponent_ge hW hW1 (by linarith)
  calc
    |jet| ≤ |jet-J*raw|+|J*raw| := by
      simpa only [sub_add_cancel] using abs_add_le (jet-J*raw) (J*raw)
    _ ≤ 8*(1+4*B+2*B^2)*K*W^(q-2)+8*K*W^(q-3) := add_le_add hCorrection hSource
    _ ≤ 8*(1+4*B+2*B^2)*K*W^(q-3)+8*K*W^(q-3) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hPowers (by positivity)) le_rfl
    _ = _ := by ring

end CriticalCollapse.RrChainC
