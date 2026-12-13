module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdLapseBulk
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdLapseBulkRows

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set DoubleNull MeasureTheory

/-- RR-64-B2, RR-64-B-C23 §5.3. The corrected first-strip lapse
and scalar rows control the integral of the three non-cancelling terms
in the commuted lapse equation, including on closed corrected sides. -/
theorem firstStrip_thirdLapseBulkFromRows {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ u b v W a m C K : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hub : u ≤ b) (hb : b < 0) (hu : |u| ≤ 1)
    (hW : 0 < W) (hW₁ : W ≤ 1) (ha : 0 ≤ a) (hm : 2 ≤ m)
    (hC : 1 ≤ C) (hK : 0 ≤ K) (hCurve : W^m*|b|^(-1:ℝ) ≤ K)
    (hSeg : ∀ t ∈ Icc u b, (t,v) ∈ D) :
    let U := partialU D
    let V := partialV D
    let L := fun q => Real.log (Ω q)
    (∀ t ∈ Icc u b,
      let X := |t|
      |Ω (t,v)| ≤ C*X^a ∧
      |V L (t,v)| ≤ C*(X^(a+1)+W^(m-1)*|b|^(-(1/2):ℝ)) ∧
      |V (V L) (t,v)| ≤ C*(X^(2*a+2)+W^(m-2)*|b|^(-(1/2):ℝ)) ∧
      |V φ (t,v)| ≤ C*(X^(a+1)+W^(m-1)*X^(-(1/2):ℝ)) ∧
      |U (V φ) (t,v)| ≤ C*(X^a+W^(m-1)*X^(-(3/2):ℝ)) ∧
      |V (V φ) (t,v)| ≤ C*(X^(2*a+2)+W^(m-2)*X^(-(1/2):ℝ)) ∧
      |U (V (V φ)) (t,v)| ≤ C*(X^(2*a+1)+W^(m-2)*X^(-(3/2):ℝ))) →
    |∫ t in u..b, Λ/2*V (V Ω) (t,v)-U (V (V φ)) (t,v)*V φ (t,v)-
        2*U (V φ) (t,v)*V (V φ) (t,v)| ≤
      (|Λ|/2*(C^2+2*C^3*(1+K))+6*C^2)*(4+Real.sqrt K)*
        (|u|^(3*a+3)+W^(m-2)*|b|^(-(1/2):ℝ)) := by
  intro U V L hRows
  let f := fun p => Λ/2*V (V Ω) p-U (V (V φ)) p*V φ p-2*U (V φ) p*V (V φ) p
  have hD := hSol.2.1
  have hvφ := contDiffOn_partialV (n := 2) hSol.2.2.2.2.1 hD
  have hvvφ := contDiffOn_partialV (n := 1) hvφ hD
  have huvvφ := contDiffOn_partialU (n := 0) hvvφ hD
  have huvφ := contDiffOn_partialU (n := 1) hvφ hD
  have hvvΩ := contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hSol.2.2.1 hD) hD
  have hf : ContinuousOn f D :=
    ((hvvΩ.continuousOn.const_mul _).sub (huvvφ.continuousOn.mul hvφ.continuousOn)).sub
      ((huvφ.continuousOn.const_mul _).mul hvvφ.continuousOn)
  have hInt : IntervalIntegrable (fun t => f (t,v)) MeasureTheory.volume u b :=
    (hf.comp (continuous_id.prodMk continuous_const).continuousOn hSeg)
    |>.intervalIntegrable_of_Icc hub
  change |∫ t in u..b, f (t,v)| ≤ _
  have hC₀ : 0 ≤ C := by linarith
  refine firstStrip_thirdLapseBulkIntegral hub hb hu hW hW₁ ha hm
    (by positivity) hCurve hInt ?_
  intro t ht
  have htn := ht.2.trans_lt hb
  have ht₁ : |t| ≤ 1 := by
    have H : |t| ≤ |u| := by rw [abs_of_neg htn,abs_of_neg (hub.trans_lt hb)]; exact neg_le_neg ht.1
    exact H.trans hu
  have hb₁ : |b| ≤ 1 := by
    have H : |b| ≤ |t| := by rw [abs_of_neg hb,abs_of_neg htn]; exact neg_le_neg ht.2
    exact H.trans ht₁
  obtain ⟨hΩ,hL,hLL,hφv,hφuv,hφvv,hφuvv⟩ := hRows t ht
  exact firstStrip_thirdLapseBulkRows hSol (hSeg t ht) (abs_pos.mpr htn.ne) ht₁
    hW hW₁ (abs_pos.mpr hb.ne) hb₁ ha hC hK hCurve hΩ hL hLL hφv hφuv hφvv hφuvv

end CriticalCollapse.EpsChainB
