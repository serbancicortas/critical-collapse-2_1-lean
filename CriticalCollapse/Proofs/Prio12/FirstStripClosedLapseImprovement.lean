module

public import CriticalCollapse.Proofs.Prio12.FirstStripClosedLapseQuadrature

@[expose] public section

namespace CriticalCollapse.Prio12
open Set MeasureTheory Riixi300

/-- RR-64-B1 (RR-64-B §3.3, L.1606). The closed-strip trace and
integrated Xi bounds imply the strong lapse row and the half-sized
relative bootstrap bound, with one cutoff over the real-index window.
The curve trace and the error primitive are only read in the closed
past where the solution is defined. -/
theorem rr64b1_closedLapseImprovement {n : ℕ} (hn : 4 ≤ n)
    {Λ A CJ : ℝ} (hΛ : Λ < 0) (hA : 0 ≤ A) (hCJ : 0 ≤ CJ) :
    ∃ U > 0, ∃ C > 0,
    ∀ {c uIn u₀ v₀ : ℝ}, 3/4 ≤ c^2 → c^2 ≤ 1-1/(2*(n:ℝ)) →
    -U ≤ uIn → (u₀,v₀) ∈ regionII c Λ uIn → u₀ < uCurve c Λ v₀ →
    ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      let E := regionIIBootXi c Λ uIn u₀ v₀
      let β := 2-alphaC c
      let γ := Model2.renormLapse D Ω r
      let γC := fun t => γ (t,vCurve c Λ t)
      let ξ := fun q : ℝ × ℝ => γ q/γC q.1
      let I := fun q : ℝ × ℝ => (ξ q-1)*|q.1|^(1-alphaC c) -
        (c^2+alphaC c)/|q.1| - partialU E (fun p => Real.log (ξ p)) q
      E ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ q ∈ E, 0 < r q) → (∀ q ∈ E, 0 < partialV D r q) →
      (∀ q ∈ E,
        |Real.log (γC q.1 / RiiX2.curveGamma |Λ| (alphaC c) q.1)| ≤ A*|q.1|^β) →
      (∀ q ∈ E, |∫ t in uCurve c Λ q.2..q.1, -I (t,q.2)| ≤ CJ*|q.1|^β) →
      ∀ q ∈ E, |γ q/gammaA c Λ q-1| ≤ C*|q.1|^β ∧
        |γ q/gammaA c Λ q-1| ≤ (1/2)*|q.1|^(β/2) := by
  let C := 2*(2*CJ+A)+1
  let δ := min 1 (1/(2*C))
  let U := δ^(2*(n:ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hU : 0 < U := Real.rpow_pos_of_pos hδ _
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hU1 : U ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by positivity)
  refine ⟨U,hU,C,hC,?_⟩
  intro c uIn u₀ v₀ hc hcMax huIn hCorner hWide D Ω r φ E β γ γC ξ I
    hSub hSol hr hSlope hCurve hJ q hq
  obtain ⟨u,v⟩ := q
  have hc0 : 0 < c^2 := by linarith only [hc]
  have hc1 : c^2 < 1 := hcMax.trans_lt (sub_lt_self _ (by positivity))
  have hcN := sq_pos_iff.mp hc0
  have hβForm : β = (1-c^2)*(c^2+2) := by dsimp [β,alphaC]; ring
  have hβ : 0 < β := by rw [hβForm]; positivity
  have hβLower : (2*(n:ℝ))⁻¹ ≤ β/2 := by
    rw [hβForm]
    have hgap : (2*(n:ℝ))⁻¹ ≤ 1-c^2 := by
      simpa only [one_div] using (show 1/(2*(n:ℝ)) ≤ 1-c^2 by linarith only [hcMax])
    nlinarith only [hgap,mul_nonneg (sub_nonneg.mpr hc1.le) hc0.le]
  have hu : u < 0 := hq.1.2.1
  have hv : v < 0 := hq.1.2.2.2
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have hAbs : |u| ≤ U := by rw [abs_of_neg hu]; exact neg_le.mp (huIn.trans hq.1.1)
  have hHalfPow : |u|^(β/2) ≤ δ := calc
    _ ≤ |u|^((2*(n:ℝ))⁻¹) := Real.rpow_le_rpow_of_exponent_ge hx (hAbs.trans hU1) hβLower
    _ ≤ U^((2*(n:ℝ))⁻¹) := Real.rpow_le_rpow hx.le hAbs (by positivity)
    _ = δ := by
      dsimp [U]
      rw [← Real.rpow_mul hδ.le,mul_inv_cancel₀ (show 2*(n:ℝ) ≠ 0 by positivity),Real.rpow_one]
  have hHalf : C*|u|^(β/2) ≤ 1/2 := calc
    _ ≤ C*(1/(2*C)) := mul_le_mul_of_nonneg_left
      (hHalfPow.trans (min_le_right _ _)) hC.le
    _ = _ := by field_simp
  have hSmall : (2*CJ+A)*|u|^β ≤ 1 := calc
    _ ≤ C*|u|^(β/2) := mul_le_mul
      (by dsimp [C]; linarith only [hCJ,hA])
      (Real.rpow_le_rpow_of_exponent_ge hx (hAbs.trans hU1) (by linarith only [hβ]))
      (Real.rpow_nonneg hx.le _) hC.le
    _ ≤ _ := hHalf.trans (by norm_num)
  let s := uCurve c Λ v
  let J := fun x => ∫ t in s..x, -I (t,v)
  have hus : u ≤ s := (xi_vCurve_le_iff_le_uCurve hcN hΛ hu hv).1 hq.1.2.2.1
  have hs := xi_uCurve_neg_of_neg hcN hΛ hv
  have hγ : 0 < γ (u,v) :=
    div_pos (hSol.2.2.2.2.2.1 _ (hSub hq)) (hSlope _ hq)
  have hJSize : ∀ x ∈ Icc u s, |J x| ≤ CJ*|x|^β := by
    intro x hx
    have hxE : (x,v) ∈ E := A3g306.mem_regionIIBootXi_slice hcN hΛ hCorner hq
      ⟨hq.2.1.trans hx.1,hx.2⟩
    exact hJ (x,v) hxE
  obtain ⟨hJC,hQuad⟩ :=
    rr64b1_closedLapseQuadrature hc0 hc1 hΛ hCorner hWide hSub hSol hr hSlope hq
  have hEstimate := RrChainC.rr64b1_gammaFromQuadrature hΛ hu hv hCJ hA hγ
    hβ hus hs hJC hJSize (hCurve _ hq) hSmall hQuad
  have hStrong := hEstimate.trans (mul_le_mul_of_nonneg_right
    (show 2*(2*CJ+A) ≤ C by dsimp [C]; linarith) (Real.rpow_nonneg hx.le _))
  refine ⟨hStrong,hStrong.trans ?_⟩
  have hPow : |u|^β = |u|^(β/2)*|u|^(β/2) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  change C*|u|^β ≤ (1/2)*|u|^(β/2)
  rw [hPow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg hx.le (β/2))

end CriticalCollapse.Prio12
