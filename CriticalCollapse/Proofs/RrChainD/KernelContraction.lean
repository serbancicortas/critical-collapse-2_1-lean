module

public import CriticalCollapse.Proofs.RrChainD.KernelWeights
public import CriticalCollapse.Proofs.RrChainD.WeightedCompact

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the exact four
terms of the composed scalar kernel, before integration. -/
theorem strip2G_kernelProduct {U W H a m : ℝ} (hU : 0 < U) (hW : 0 < W) :
    (H*(U^(a+1)+W^(2*m-1)*U^(-1 : ℝ))) *
      (H*U^(-1 : ℝ)*W*(U^(a+(3 : ℝ)/2)+W^(m-1))) =
    H^2*(W*U^(2*a+(3 : ℝ)/2)+W^m*U^a+
      W^(2*m)*U^(a-(1 : ℝ)/2)+W^(3*m-1)*U^(-2 : ℝ)) := by
  have t1 : U^(a+1)*U^(-1 : ℝ)*U^(a+(3 : ℝ)/2) = U^(2*a+(3 : ℝ)/2) := by
    rw [← Real.rpow_add hU, ← Real.rpow_add hU]
    congr 1
    ring
  have t2 : U^(a+1)*U^(-1 : ℝ) = U^a := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have t3 : U^(-1 : ℝ)*U^(-1 : ℝ)*U^(a+(3 : ℝ)/2) = U^(a-(1 : ℝ)/2) := by
    rw [← Real.rpow_add hU, ← Real.rpow_add hU]
    congr 1
    ring
  have t4 : U^(-1 : ℝ)*U^(-1 : ℝ) = U^(-2 : ℝ) := by
    rw [← Real.rpow_add hU]
    norm_num
  have w1 : W*W^(m-1) = W^m := by
    calc
      _ = W^(1 : ℝ)*W^(m-1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hW]; congr 1; ring
  have w2 : W*W^(2*m-1) = W^(2*m) := by
    calc
      _ = W^(1 : ℝ)*W^(2*m-1) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hW]; congr 1; ring
  have w3 : W*W^(m-1)*W^(2*m-1) = W^(3*m-1) := by
    rw [w1, ← Real.rpow_add hW]
    congr 1
    ring
  calc
    _ = H^2*(W*(U^(a+1)*U^(-1 : ℝ)*U^(a+(3 : ℝ)/2))+
      (W*W^(m-1))*(U^(a+1)*U^(-1 : ℝ))+
      (W*W^(2*m-1))*(U^(-1 : ℝ)*U^(-1 : ℝ)*U^(a+(3 : ℝ)/2))+
      (W*W^(m-1)*W^(2*m-1))*(U^(-1 : ℝ)*U^(-1 : ℝ))) := by ring
    _ = _ := by rw [t1,t2,t3,t4,w3,w1,w2]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): uniform small
cone size absorbs the complete composed scalar kernel. The width and
kernel coefficients precede the cone; the source theta is positive for
every admissible index. -/
theorem strip2G_kernelContraction {uIn uEnd wEnd R K H a m : ℝ}
    {A B : ℝ × ℝ → ℝ}
    (hEnd : uEnd < 0) (hw : wEnd < 0) (hR : |uIn| ≤ R) (hR1 : R ≤ 1)
    (hK : 1 ≤ K) (hH : 0 ≤ H) (ha : (3 : ℝ)/4 ≤ a) (hm : 4 ≤ m)
    (hwidth : |wEnd| ≤ K*|uEnd|^((a+2)/(2*m)))
    (hsmall : 4*H^2*K^(3*m)*R^((a+1)/2-(a+2)/(2*m)) ≤ (1 : ℝ)/2)
    (hA : ContinuousOn A (strip2 uIn uEnd wEnd))
    (hB : ContinuousOn B (strip2 uIn uEnd wEnd))
    (hBp : ∀ p ∈ strip2 uIn uEnd wEnd, 0 ≤ B p)
    (hAbound : ∀ p ∈ strip2 uIn uEnd wEnd,
      A p ≤ H*(|p.1|^(a+1)+|wEnd|^(2*m-1)*|p.1|^(-1 : ℝ)))
    (hBbound : ∀ p ∈ strip2 uIn uEnd wEnd, B p ≤ H*|p.1|^(-1 : ℝ)) :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      (∫ s in p.1..uEnd, A (s,p.2)*
        (∫ z in wEnd..p.2, B (s,z)*(|s|^(a+(3 : ℝ)/2)+|z|^(m-1)))) ≤
      ((1 : ℝ)/2)*(|p.1|^(a+(3 : ℝ)/2)+|p.2|^(m-1)) := by
  let D := strip2 uIn uEnd wEnd
  let W := fun p : ℝ × ℝ => |p.1|^(a+(3 : ℝ)/2)+|p.2|^(m-1)
  have hWe : 0 < |wEnd| := abs_pos.mpr hw.ne
  have hWc : ContinuousOn W D :=
    (continuous_fst.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (abs_ne_zero.mpr (hp.2.1.trans_lt hEnd).ne))).add
      (continuous_snd.abs.continuousOn.rpow_const (fun _ _ => Or.inr (by linarith)))
  have hWpos : ∀ p ∈ D, 0 ≤ W p := fun p hp => by dsimp [W]; positivity
  intro p hp
  rcases p with ⟨u,w⟩
  have hUU : |u| ≤ R := by
    have hneg := hp.2.1.trans_lt hEnd
    rw [abs_of_neg hneg]
    have hni : uIn < 0 := hp.1.trans_lt hneg
    have HI := hR
    rw [abs_of_neg hni] at HI
    linarith only [hp.1,HI]
  have hmapV (s : ℝ) (hs : s ∈ Icc uIn uEnd) :
      MapsTo (fun z => (s,z)) (Icc wEnd w) D := by
    intro z hz
    exact ⟨hs.1,hs.2,hz.1,hz.2.trans hp.2.2.2⟩
  have hinner : ∀ s ∈ Icc uIn uEnd,
      (∫ z in wEnd..w, B (s,z)*W (s,z)) ≤
        H*|s|^(-1 : ℝ)*|wEnd| *(|s|^(a+(3 : ℝ)/2)+|wEnd|^(m-1)) := by
    intro s hs
    have hSi : IntervalIntegrable (fun z => B (s,z)*W (s,z)) volume wEnd w := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hp.2.2.1]
      exact (hB.mul hWc).comp (continuousOn_const.prodMk continuousOn_id) (hmapV s hs)
    let Q := H*|s|^(-1 : ℝ)*(|s|^(a+(3 : ℝ)/2)+|wEnd|^(m-1))
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have Hmono : (∫ z in wEnd..w, B (s,z)*W (s,z)) ≤ ∫ z in wEnd..w, Q := by
      apply intervalIntegral.integral_mono_on hp.2.2.1 hSi intervalIntegrable_const
      intro z hz
      have hzW : |z| ≤ |wEnd| := by
        rw [abs_of_nonpos (hz.2.trans hp.2.2.2), abs_of_neg hw]
        linarith only [hz.1]
      have H := mul_le_mul (hBbound (s,z) (hmapV s hs hz))
        (add_le_add_right (Real.rpow_le_rpow (abs_nonneg z) hzW (by linarith : 0 ≤ m-1)) _)
        (hWpos (s,z) (hmapV s hs hz)) (by positivity : 0 ≤ H*|s|^(-1 : ℝ))
      exact H
    rw [intervalIntegral.integral_const, smul_eq_mul] at Hmono
    have hlen : w-wEnd ≤ |wEnd| := by rw [abs_of_neg hw]; linarith only [hp.2.2.2]
    have HH := Hmono.trans (mul_le_mul_of_nonneg_right hlen hQ)
    dsimp [Q] at HH
    convert HH using 1
    ring
  have hmapU : MapsTo (fun s => (s,w)) (Icc u uEnd) D := by
    intro s hs
    exact ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩
  have hAc : ContinuousOn (fun s => A (s,w)) (Icc u uEnd) :=
    hA.comp (continuousOn_id.prodMk continuousOn_const) hmapU
  have hIc : ContinuousOn (fun s => ∫ z in wEnd..w, B (s,z)*W (s,z)) (Icc u uEnd) :=
    (strip2_verticalIntegralContinuousOn hp.2.2 (hB.mul hWc)).mono
      (fun s hs => ⟨hp.1.trans hs.1,hs.2⟩)
  let P := fun s : ℝ =>
    |wEnd| *|s|^(2*a+(3 : ℝ)/2)+|wEnd|^m*|s|^a+
      |wEnd|^(2*m)*|s|^(a-(1 : ℝ)/2)+|wEnd|^(3*m-1)*|s|^(-2 : ℝ)
  have hPi : IntervalIntegrable P volume u uEnd :=
    (((strip2_powerIntegrable hp.2.1 hEnd (2*a+(3 : ℝ)/2)).const_mul _).add
      ((strip2_powerIntegrable hp.2.1 hEnd a).const_mul _) |>.add
      ((strip2_powerIntegrable hp.2.1 hEnd (a-(1 : ℝ)/2)).const_mul _) |>.add
      ((strip2_powerIntegrable hp.2.1 hEnd (-2 : ℝ)).const_mul _))
  have HI : (∫ s in u..uEnd, A (s,w)*(∫ z in wEnd..w, B (s,z)*W (s,z))) ≤
      H^2*(∫ s in u..uEnd, P s) := by
    calc
      _ ≤ ∫ s in u..uEnd, H^2*P s := by
        apply intervalIntegral.integral_mono_on hp.2.1
          (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hp.2.1]; exact hAc.mul hIc)
          (hPi.const_mul _)
        intro s hs
        have hsI : s ∈ Icc uIn uEnd := ⟨hp.1.trans hs.1,hs.2⟩
        have hInn : 0 ≤ ∫ z in wEnd..w, B (s,z)*W (s,z) :=
          intervalIntegral.integral_nonneg hp.2.2.1
            (fun z hz => mul_nonneg (hBp (s,z) (hmapV s hsI hz)) (hWpos (s,z) (hmapV s hsI hz)))
        have Hbound := mul_le_mul (hAbound (s,w) (hmapU hs)) (hinner s hsI) hInn
          (by positivity : 0 ≤ H*(|s|^(a+1)+|wEnd|^(2*m-1)*|s|^(-1 : ℝ)))
        exact Hbound.trans_eq (strip2G_kernelProduct
          (abs_pos.mpr (hs.2.trans_lt hEnd).ne) hWe)
      _ = _ := intervalIntegral.integral_const_mul _ _
  have HI2 := mul_le_mul_of_nonneg_left
    (strip2G_composedKernelPolynomialIntegral hp.2.1 hEnd hUU hR1 hWe.le hK ha hm hwidth)
    (sq_nonneg H)
  have HI3 := mul_le_mul_of_nonneg_right hsmall
    (Real.rpow_nonneg (abs_nonneg u) (a+(3 : ℝ)/2))
  have hwPow : 0 ≤ |w|^(m-1) := by positivity
  dsimp only [P] at HI
  change _ ≤ ((1 : ℝ)/2)*W (u,w)
  dsimp only [W]
  nlinarith only [HI,HI2,HI3,hwPow]

end CriticalCollapse.RrChainD
