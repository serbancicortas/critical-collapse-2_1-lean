module

public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangle

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8).
An incoming slice uses the same matching-curve preimage as the full
strip. The energy triangle at that slice is contained in the original
triangle, including when the slice degenerates to a point. -/
theorem rr64c1_restrictMatchingTriangle {uIn u b uEnd : ℝ} {t : ℝ → ℝ}
    (hIn : uIn ≤ u) (hub : u ≤ b) (hEnd : b ≤ uEnd) (ht : Continuous t)
    (hMono : StrictMonoOn t (Icc uIn uEnd)) :
    let s := Function.invFunOn t (Icc u b)
    ∀ y ∈ Icc (t u) (t b),
      s y ∈ Icc u b ∧ t (s y) = y ∧
      Function.invFunOn t (Icc uIn uEnd) y = s y ∧
      ((Icc u (s y) ×ˢ Icc (t u) y) ∩ {q | t q.1 ≤ q.2}) ⊆
        ((Icc u b ×ˢ Icc (t u) (t b)) ∩ {q | t q.1 ≤ q.2}) := by
  intro s y hy
  have hSub : Icc u b ⊆ Icc uIn uEnd := Icc_subset_Icc hIn hEnd
  have hLocal := hMono.mono hSub
  have hImage : t '' Icc u b = Icc (t u) (t b) :=
    ht.continuousOn.image_Icc_of_monotoneOn hub hLocal.monotoneOn
  have hPre : y ∈ t '' Icc u b := hImage ▸ hy
  have hMem : s y ∈ Icc u b := Function.invFunOn_mem hPre
  have hAt : t (s y) = y := Function.invFunOn_eq hPre
  refine ⟨hMem,hAt,?_,?_⟩
  · have hFull : y ∈ t '' Icc uIn uEnd := image_mono hSub hPre
    exact hMono.injOn (Function.invFunOn_mem hFull) (hSub hMem)
      ((Function.invFunOn_eq hFull).trans hAt.symm)
  · intro q hq
    exact ⟨⟨⟨hq.1.1.1,hq.1.1.2.trans hMem.2⟩,⟨hq.1.2.1,hq.1.2.2.trans hy.2⟩⟩,hq.2⟩

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2, 2.7–2.8).
The actual prescribed matching curve and its restricted inverse
satisfy the two power bounds needed by the bulk estimates. The
coefficients are fixed before the cone, epsilon, and the endpoints. -/
theorem rr64c1_triangleCurveWidths {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := Elem.b0c n
    let beta := (c^2+2)*(1-c^2)
    ∃ K > 0, ∃ k > 0, ∀ {eps u b : ℝ},
      0 < eps → eps ≤ 1/16 → -1 ≤ u → u ≤ b → b ≤ Elem.uEps eps →
      let t := fun x => -|NCData.vCurveEps c Λ eps x|^(1/(2*(n : ℝ)))
      let s := Function.invFunOn t (Icc u b)
      |t u| ≤ K*|u|^beta ∧
      ∀ y ∈ Icc (t u) (t b), k*|y|^(1/beta) ≤ -s y := by
  intro c beta
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hC := Elem.b0Par_c_sq n hn
  have hRatio : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    rw [hC]
    field_simp
  have hBeta : beta = (c^2+2)/(2*(n : ℝ)) := by
    dsimp only [beta]
    rw [show 1-c^2 = 1/(2*(n : ℝ)) by linarith only [hC]]
    ring
  have hBeta₀ : 0 < beta := by rw [hBeta]; positivity
  obtain ⟨Clo,hClo,Chi,hChi,hWidth⟩ := rr64c1_prescribedCurveWidth hn hΛ
  refine ⟨Chi,hChi,Chi^(-1/beta),by positivity,?_⟩
  intro eps u b he he₁ hu hub hb t s
  have hcE : NCData.cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr (by linarith)).ne' (Elem.b0Par_c_pos n hn).ne'
  have hbNeg := hb.trans_lt (Elem.uEps_neg he)
  let q : ℝ := 1/(2*(n : ℝ))
  let gamma := ((NCData.cEps c eps)^2+2)*q
  have hK : 0 < NCData.curveCoeffEps c Λ eps :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hGamma : 0 < gamma := by dsimp [gamma,q]; positivity
  have hFormula : t = fun x => -((NCData.curveCoeffEps c Λ eps)^q*|x|^gamma) := by
    funext x
    have hAlpha : NCData.alphaEps c eps / (NCData.cEps c eps)^2 =
        (NCData.cEps c eps)^2+1 := by unfold NCData.alphaEps; field_simp
    have hCurve : NCData.vCurveEps c Λ eps x =
        -(NCData.curveCoeffEps c Λ eps*|x|^((NCData.cEps c eps)^2+2)) := by
      unfold NCData.vCurveEps
      rw [hAlpha]
      dsimp [NCData.curveCoeffEps]
      ring_nf
    change -|NCData.vCurveEps c Λ eps x|^q = _
    rw [hCurve,abs_neg,abs_of_nonneg (by positivity),Real.mul_rpow hK.le (by positivity),
      ← Real.rpow_mul (abs_nonneg x)]
  have ht : Continuous t := hFormula ▸ SmallB151.continuous_negPow hGamma.le
  have hMono : StrictMonoOn t (Icc u b) := by
    rw [hFormula]
    exact (SmallB151.strictMonoOn_negPow (Real.rpow_pos_of_pos hK q) hGamma).mono
      (fun x hx => hx.2.trans hbNeg.le)
  have hBound (x : ℝ) (hx : x ∈ Icc u b) : |t x| ≤ Chi*|x|^beta := by
    rw [hBeta]
    simpa only [t,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using
      (hWidth hRatio he he₁ ⟨hu.trans hx.1,hx.2.trans hb⟩).2
  refine ⟨hBound u (left_mem_Icc.mpr hub),?_⟩
  intro y hy
  have hImage := ht.continuousOn.image_Icc_of_monotoneOn hub hMono.monotoneOn
  have hPre : y ∈ t '' Icc u b := by rwa [hImage]
  have hAt : t (s y) = y := Function.invFunOn_eq hPre
  have hMem : s y ∈ Icc u b := Function.invFunOn_mem hPre
  have hSlice := hBound (s y) hMem
  rw [hAt] at hSlice
  have hNeg : s y < 0 := hMem.2.trans_lt hbNeg
  have hPow := Real.rpow_le_rpow (abs_nonneg y) hSlice (one_div_nonneg.mpr hBeta₀.le)
  rw [Real.mul_rpow hChi.le (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _), show beta*(1/beta) = 1 by field_simp,
    Real.rpow_one, abs_of_neg hNeg] at hPow
  calc
    _ = (Chi^(1/beta))⁻¹ * |y|^(1/beta) := by
      rw [show -1/beta = -(1/beta) by ring, Real.rpow_neg hChi.le]
    _ ≤ (Chi^(1/beta))⁻¹ * (Chi^(1/beta) * -s y) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = -s y := by field_simp [(Real.rpow_pos_of_pos hChi (1/beta)).ne']

end CriticalCollapse.RrChainE
