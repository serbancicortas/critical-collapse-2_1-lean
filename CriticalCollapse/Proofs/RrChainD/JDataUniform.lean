module

public import CriticalCollapse.Proofs.RrChainD.JDataPowers

@[expose] public section
namespace CriticalCollapse.RrChainD

/-- STRIP2-J source-width admissibility (STRIP2-CLOSE sections 1.3,
5.2): a cutoff depending only on the standing width coefficient and
exponents ensures the required dimensionless smallness. The cutoff
precedes both the outgoing cone scale T and its point W. -/
theorem strip2J_uniformDataSmallness {K a m : ℝ}
    (hK : 1 ≤ K) (ha : (3/4 : ℝ) ≤ a) (hm : 4 ≤ m) :
    ∃ R > 0, R ≤ 1 ∧ ∀ T W : ℝ,
      0 < T → T ≤ R → 0 ≤ W →
      W ≤ K*T^((a+2)/(2*m)) → W^m*T^(-(1 : ℝ)/2) ≤ 1 := by
  have hK0 : 0 < K := by linarith only [hK]
  have hm0 : 0 < m := by linarith only [hm]
  have ha0 : 0 < a+1 := by linarith only [ha]
  let b := 1/(K^m)
  let R := min 1 (b^(2/(a+1)))
  have hb : 0 < b := by dsimp [b]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R,hR,min_le_left _ _,?_⟩
  intro T W hT hTR hW hwidth
  have hRpow : (b^(2/(a+1)))^((a+1)/2) = b := by
    rw [← Real.rpow_mul hb.le]
    have he : 2/(a+1)*((a+1)/2) = 1 := by field_simp
    rw [he,Real.rpow_one]
  have hTp : T^((a+1)/2) ≤ b := by
    calc
      _ ≤ (b^(2/(a+1)))^((a+1)/2) :=
        Real.rpow_le_rpow hT.le (hTR.trans (min_le_right _ _)) (by positivity)
      _ = b := hRpow
  have hWm := Real.rpow_le_rpow hW hwidth hm0.le
  have hwpower : (K*T^((a+2)/(2*m)))^m = K^m*T^((a+2)/2) := by
    rw [Real.mul_rpow hK0.le (by positivity),← Real.rpow_mul hT.le]
    congr 2
    field_simp
  rw [hwpower] at hWm
  calc
    _ ≤ (K^m*T^((a+2)/2))*T^(-(1 : ℝ)/2) := by gcongr
    _ = K^m*T^((a+1)/2) := by
      rw [mul_assoc,← Real.rpow_add hT]
      congr 2
      ring
    _ ≤ K^m*b := by gcongr
    _ = 1 := by dsimp [b]; field_simp

/-- STRIP2-J outgoing data products (STRIP2-CLOSE section 5.2):
all five sharp-loss estimates on the full closed outgoing interval,
with an arbitrary standing width coefficient. One positive cutoff
is chosen before T and W; the numerical coefficient 24 is uniform. -/
theorem strip2J_uniformDataPowerProducts {K a m : ℝ}
    (hK : 1 ≤ K) (ha : (3/4 : ℝ) ≤ a) (hm : 4 ≤ m) :
    ∃ R > 0, R ≤ 1 ∧ ∀ T W : ℝ,
      0 < T → T ≤ R → 0 ≤ W → W ≤ 1 →
      W ≤ K*T^((a+2)/(2*m)) →
      let D := T^(a+2)+W^(2*m-1)
      let P1 := T^(a+1)+W^(m-1)*T^(-(1 : ℝ)/2)
      let P2 := T^(2*a+2)+W^(m-2)*T^(-(1 : ℝ)/2)
      let R2 := T^(2*a+3)+T^(a+2)*W^(m-1-m/(a+2))+W^(2*m-2)
      let L1 := T^(a+1)+W^(m-1-m/(a+2))
      let L2 := T^(2*a+2)+W^(m-2-m/(a+2))
      let Q := T^(-(1/(4*m-2)))*
        (T^(3*a+3)+W^(m-2-m/(a+2))+W^(m-3)*T^(-(1 : ℝ)/2))
      P1^2*L1 ≤ 24*Q ∧ T*P1*P2*L1/D ≤ 24*Q ∧
      T*P1^2*R2*L1/D^2 ≤ 24*Q ∧ T*P1^2*L2/D ≤ 24*Q ∧
      T^2*P1^4*L1/D^2 ≤ 24*Q := by
  obtain ⟨R,hR,hR1,HS⟩ := strip2J_uniformDataSmallness hK ha hm
  refine ⟨R,hR,hR1,?_⟩
  intro T W hT hTR hW hW1 hwidth
  exact strip2J_dataPowerProducts_closed hT (hTR.trans hR1) hW hW1 ha hm
    (HS T W hT hTR hW hwidth)

end CriticalCollapse.RrChainD
