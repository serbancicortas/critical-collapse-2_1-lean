module

public import CriticalCollapse.Proofs.RrChainD.PowerIntegrals

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.3): the strip width
converts the outgoing-cone half-power loss to the exact spatial weight.
The zero edge is included. -/
theorem strip2_widthHalfLoss {T W q b K : ℝ}
    (hT : 0 < T) (hW : 0 ≤ W) (hq : 0 ≤ q) (hb : q ≤ b)
    (hwidth : W ^ q ≤ K * T ^ ((1 : ℝ)/2)) :
    W ^ b * T ^ (-(1 : ℝ)/2) ≤ K * W ^ (b-q) := by
  have he : W ^ b = W ^ (b-q) * W ^ q := by
    rw [← Real.rpow_add_of_nonneg hW (by linarith) hq]
    congr 1
    ring
  have hTT : T ^ ((1 : ℝ)/2) * T ^ (-(1 : ℝ)/2) = 1 := by
    rw [← Real.rpow_add hT]
    norm_num
  calc
    W ^ b * T ^ (-(1 : ℝ)/2) =
        W ^ (b-q) * W ^ q * T ^ (-(1 : ℝ)/2) := by rw [he]
    _ ≤ W ^ (b-q) * (K*T ^ ((1 : ℝ)/2)) * T ^ (-(1 : ℝ)/2) := by gcongr
    _ = K * W ^ (b-q) * (T ^ ((1 : ℝ)/2) * T ^ (-(1 : ℝ)/2)) := by ring
    _ = K * W ^ (b-q) := by rw [hTT, mul_one]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.3): the L.2701
first-lapse row follows from the actual closed-strip transport, its full
outgoing datum, G1 and S1. The coefficient is explicit, independent of the
cone scales, and all four edges are covered. This analytic deduction
leaves the numerical G1/S1 inputs explicit. -/
theorem strip2G_firstLapseBound {Λ uIn uEnd wEnd a m K C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hEnd : uEnd < 0) (ha : 0 ≤ a) (hm : 4 ≤ m) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hwidth : |wEnd| ^ (m/(a+2)) ≤ K * |uEnd| ^ ((1 : ℝ)/2))
    (hScalarU : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialU (strip2 uIn uEnd wEnd) φ p| ≤ C * |p.1| ^ (-1 : ℝ))
    (hScalarV : ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) φ p| ≤
        C * (|p.1| ^ (a+1) + |p.2| ^ (m-1) * |p.1| ^ (-(1 : ℝ)/2)))
    (hLapse : ∀ p ∈ strip2 uIn uEnd wEnd, Ω p ≤ C * |p.1| ^ a)
    (hDatum : ∀ w ∈ Icc wEnd 0,
      |partialV (strip2 uIn uEnd wEnd) (fun p => Real.log (Ω p)) (uEnd,w)| ≤
        C * (|uEnd| ^ (a+1) + |w| ^ (m-1-m/(a+2)))) :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      |partialV (strip2 uIn uEnd wEnd) (fun p => Real.log (Ω p)) p| ≤
        (C + (C^2 + |Λ| *C)*(1+2*K)) *
          (|p.1| ^ (a+1) + |p.2| ^ (m-1-m/(a+2))) := by
  let D := strip2 uIn uEnd wEnd
  let M := C^2 + |Λ| *C
  let F := fun p => -partialU D φ p * partialV D φ p + (Λ/2)*Ω p
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hq : 0 ≤ m/(a+2) := div_nonneg (by linarith) (by linarith)
  have hb : m/(a+2) ≤ m-1 := by
    have H := div_le_div_of_nonneg_left (by linarith : 0 ≤ m)
      (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ a+2)
    linarith
  have hsource : ∀ p ∈ D, |F p| ≤
      M*(|p.1| ^ a + |p.2| ^ (m-1) * |p.1| ^ (-(3 : ℝ)/2)) := by
    intro p hp
    have hU : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
    have he : |p.1| ^ (-1 : ℝ) *
        (|p.1| ^ (a+1) + |p.2| ^ (m-1) * |p.1| ^ (-(1 : ℝ)/2)) =
        |p.1| ^ a + |p.2| ^ (m-1) * |p.1| ^ (-(3 : ℝ)/2) := by
      calc
        _ = |p.1| ^ (-1 : ℝ) * |p.1| ^ (a+1) +
            |p.2| ^ (m-1) * (|p.1| ^ (-1 : ℝ) * |p.1| ^ (-(1 : ℝ)/2)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hU, ← Real.rpow_add hU]
          congr 1
          · congr 1
            ring
          · norm_num
    have H1 : |partialU D φ p * partialV D φ p| ≤
        C^2*(|p.1| ^ a + |p.2| ^ (m-1) * |p.1| ^ (-(3 : ℝ)/2)) := by
      rw [abs_mul, ← he]
      convert mul_le_mul (hScalarU p hp) (hScalarV p hp) (abs_nonneg _)
        (by positivity) using 1
      ring
    have H2 : |(Λ/2)*Ω p| ≤ |Λ| *C*|p.1| ^ a := by
      rw [abs_mul, abs_of_pos (hsol.2.2.2.2.2.1 p hp), abs_div]
      norm_num
      have H := mul_le_mul_of_nonneg_left (hLapse p hp) (abs_nonneg Λ)
      have HO := (hsol.2.2.2.2.2.1 p hp).le
      nlinarith only [H, mul_nonneg (abs_nonneg Λ) HO]
    have Htri := abs_add_le (-partialU D φ p * partialV D φ p) ((Λ/2)*Ω p)
    rw [neg_mul, abs_neg] at Htri
    have hn : 0 ≤ |Λ| *C*(|p.2| ^ (m-1) * |p.1| ^ (-(3 : ℝ)/2)) := by positivity
    dsimp only [F, M] at *
    simp only [neg_mul] at Htri ⊢
    nlinarith only [H1,H2,Htri,hn]
  intro p hp
  rcases p with ⟨u,w⟩
  have hU : 0 < |u| := abs_pos.mpr (hp.2.1.trans_lt hEnd).ne
  have hT : 0 < |uEnd| := abs_pos.mpr hEnd.ne
  have hTU : |uEnd| ≤ |u| := by
    rw [abs_of_neg hEnd, abs_of_neg (hp.2.1.trans_lt hEnd)]
    linarith only [hp.2.1]
  have hW : |w| ≤ |wEnd| := by
    rw [abs_of_nonpos hp.2.2.2, abs_of_nonpos (hp.2.2.1.trans hp.2.2.2)]
    linarith only [hp.2.2.1]
  have hwidthW := (Real.rpow_le_rpow (abs_nonneg w) hW hq).trans hwidth
  have hloss := strip2_widthHalfLoss hT (abs_nonneg w) hq hb hwidthW
  have hDen : |u| ^ (a+1) / (a+1) ≤ |u| ^ (a+1) :=
    div_le_self (Real.rpow_nonneg (abs_nonneg u) _) (by linarith)
  have hIntegral := strip2G_firstLapseWeightIntegral hp.2.1 hEnd ha (abs_nonneg w) (b := m-1)
  have hweight : IntervalIntegrable
      (fun s : ℝ => |s| ^ a + |w| ^ (m-1) * |s| ^ (-(3 : ℝ)/2))
      MeasureTheory.volume u uEnd :=
    (strip2_powerIntegrable hp.2.1 hEnd a).add
      ((strip2_powerIntegrable hp.2.1 hEnd (-(3 : ℝ)/2)).const_mul _)
  have hpath : MapsTo (fun s => (s,w)) (Icc u uEnd) D := by
    intro s hs
    exact ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩
  have hFc : ContinuousOn F D := by
    have hf := hsol.2.2.2.2.1
    have hD := hsol.2.1
    exact (((contDiffOn_partialU (n := 2) hf hD).continuousOn.neg.mul
      (contDiffOn_partialV (n := 2) hf hD).continuousOn).add
      (hsol.2.2.1.continuousOn.const_mul (Λ/2)))
  have hFi : IntervalIntegrable (fun s => F (s,w)) MeasureTheory.volume u uEnd := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.2.1]
    exact hFc.comp (continuousOn_id.prodMk continuousOn_const) hpath
  have hI : |∫ s in u..uEnd, F (s,w)| ≤
      M*(|u| ^ (a+1) + 2*K*|w| ^ (m-1-m/(a+2))) := by
    calc
      _ ≤ ∫ s in u..uEnd, |F (s,w)| := intervalIntegral.abs_integral_le_integral_abs hp.2.1
      _ ≤ ∫ s in u..uEnd, M*(|s| ^ a + |w| ^ (m-1) * |s| ^ (-(3 : ℝ)/2)) :=
        intervalIntegral.integral_mono_on hp.2.1 hFi.abs (hweight.const_mul M)
          (fun s hs => hsource (s,w) (hpath hs))
      _ = M*(∫ s in u..uEnd, |s| ^ a + |w| ^ (m-1) * |s| ^ (-(3 : ℝ)/2)) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by gcongr; linarith only [hIntegral,hDen,hloss]
  have H := strip2G_lapseIntegral hsol hp
  change partialV D (fun p => Real.log (Ω p)) (u,w) =
    partialV D (fun p => Real.log (Ω p)) (uEnd,w) - ∫ s in u..uEnd, F (s,w) at H
  rw [H]
  have ht := abs_sub (partialV D (fun p => Real.log (Ω p)) (uEnd,w)) (∫ s in u..uEnd, F (s,w))
  have hD' : |partialV D (fun p => Real.log (Ω p)) (uEnd,w)| ≤
      C*(|u| ^ (a+1)+|w| ^ (m-1-m/(a+2))) := by
    exact (hDatum w hp.2.2).trans (by gcongr)
  have hp0 : 0 ≤ |u| ^ (a+1) := by positivity
  have hw0 : 0 ≤ |w| ^ (m-1-m/(a+2)) := by positivity
  dsimp only [M] at *
  nlinarith only [ht,hD',hI, mul_nonneg hK (mul_nonneg hM hp0), mul_nonneg hM hw0]

end CriticalCollapse.RrChainD
