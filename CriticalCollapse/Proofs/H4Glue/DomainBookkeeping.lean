module

public import CriticalCollapse.Proofs.H4Glue.DomainRadius
public import CriticalCollapse.Proofs.H4Glue.DomainIntegral

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Upg277

/-- Graph node H4-RII#exponent-bookkeeping (H4MG-CLOSE L15–69):
the physical source integral follows directly from the lower-order
Region II rows, with H4-R4II proved internally from Raychaudhuri.
The curve power needed in that estimate follows from the same source
comparability used in integration. The coefficient precedes every
cone, endpoint and solution-domain parameter. -/
theorem h4Rii_exponentBookkeeping_from_source_rows (n c0 C : ℝ)
    (hn : 4 ≤ n) (hc0 : 0 < c0) (hC : 2 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (U W V : ℝ) (D : Set (ℝ × ℝ)) (Λ : ℝ)
      (Ω r φ : ℝ × ℝ → ℝ),
      0 < U → U ≤ 1 → 0 < V → V ≤ 1 → c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      IsDoubleNullSolution 4 Λ D Ω r φ →
      D ⊆ closure (interior D) →
      (∀ p ∈ D, 0 < r p) →
      (∀ x ∈ Icc (-U) (-W), (x,-V) ∈ D) →
      (∀ x ∈ Icc (-U) (-W), |x|/4 ≤ r (x,-V)) →
      let c2 := (2*n-1)/(2*n)
      (∀ x ∈ Icc (-U) (-W), |(partialU D φ (x,-V))| ≤ C*(sourceMonomial |x| V W (-1,0,0)+sourceMonomial |x| V W (1-c2*(c2+1),0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[1] r) (x,-V))| ≤ C*(sourceMonomial |x| V W (c2+2,0,0)+sourceMonomial |x| V W (0,2*n-1,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[2] r) (x,-V))| ≤ C*(sourceMonomial |x| V W (2*c2+3,0,0)+sourceMonomial |x| V W (c2+2,n-1,-1/2)+sourceMonomial |x| V W (0,2*n-2,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[3] r) (x,-V))| ≤ C*(sourceMonomial |x| V W (3*c2+4,0,0)+sourceMonomial |x| V W (c2+2,n-2,-1/2)+sourceMonomial |x| V W (0,2*n-3,0))) →
      (∀ x ∈ Icc (-U) (-W), |(partialU D r (x,-V))| ≤ C*(sourceMonomial |x| V W (0,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[1] (partialU D r)) (x,-V))| ≤ C*(sourceMonomial |x| V W (c2+1,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[2] (partialU D r)) (x,-V))| ≤ C*(sourceMonomial |x| V W (2*c2+2,0,0)+sourceMonomial |x| V W (c2+1,n-1,-1/2))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[1] φ) (x,-V))| ≤ C*(sourceMonomial |x| V W (-1/2,n-1,0)+sourceMonomial |x| V W (c2+1,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[1] (partialU D φ)) (x,-V))| ≤ C*(sourceMonomial |x| V W (-3/2,n-1,0)+sourceMonomial |x| V W (c2,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[2] φ) (x,-V))| ≤ C*(sourceMonomial |x| V W (-1/2,n-2,0)+sourceMonomial |x| V W (2*c2+2,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[2] (partialU D φ)) (x,-V))| ≤ C*(sourceMonomial |x| V W (-3/2,n-2,0)+sourceMonomial |x| V W (2*c2+1,0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[3] φ) (x,-V))| ≤ C*(sourceMonomial |x| V W (3*c2+3,0,0)+sourceMonomial |x| V W (-1/2,n-3,0)+sourceMonomial |x| V W (c2+1,n-2,-1/2))) →
      (∀ x ∈ Icc (-U) (-W), |r (x,-V)| ≤ C*(sourceMonomial |x| V W ((1),(0),(0)))) →
      (∀ x ∈ Icc (-U) (-W), |((partialV D)^[1] (fun q => Real.log (Ω q))) (x,-V)| ≤ C*(sourceMonomial |x| V W ((c2 + 1),(0),(0))+sourceMonomial |x| V W ((0),(n - 1),(-1/2)))) →
      (∀ x ∈ Icc (-U) (-W), |((partialV D)^[2] (fun q => Real.log (Ω q))) (x,-V)| ≤ C*(sourceMonomial |x| V W ((2*c2 + 2),(0),(0))+sourceMonomial |x| V W ((0),(n - 2),(-1/2)))) →
      (∀ x ∈ Icc (-U) (-W), |((partialV D)^[3] (fun q => Real.log (Ω q))) (x,-V)| ≤ C*(sourceMonomial |x| V W ((3*c2 + 3),(0),(0))+sourceMonomial |x| V W ((0),(n - 2),(-1/2))+sourceMonomial |x| V W ((-1/2),(n - 3),(0)))) →
      (∫ x in (-U)..(-W), |(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) (x,-V)|) ≤
        A*(((h4RiiMonomials n).map
          (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum+V^(h4RiiBeta n)) := by
  let K := max (1:ℝ) c0⁻¹
  let B := 1000*C^4*K^4
  let C' := max C B
  have hK : 1 ≤ K := le_max_left _ _
  have hCC : C ≤ C' := le_max_left _ _
  have hBC : B ≤ C' := le_max_right _ _
  have hC' : 2 ≤ C' := hC.trans hCC
  obtain ⟨A,hA,hestimate⟩ := h4Rii_exponentBookkeeping_domain_of_inputs n c0 C' hn hc0 hC'
  refine ⟨A,hA,?_⟩
  intro U W V D Λ Ω r φ hU hU1 hV hV1 hcurve hWU hsol hint hr hmap hrad
  dsimp only
  intro hpu hr1 hr2 hr3 hru hruv hruvv hpv hpuv hpvv hpuvv hpvvv hrupper hl1 hl2 hl3
  have hW : 0 < W := (by positivity : 0 < c0*V^(4*n^2/(6*n-1))).trans_le hcurve
  have hgamma : 4*n^2/(6*n-1) ≤ n := by
    rw [div_le_iff₀ (by linarith only [hn] : 0 < 6*n-1)]
    nlinarith only [hn]
  have hpower : V^n ≤ K*W := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hV hV1 hgamma
    have hcp : V^(4*n^2/(6*n-1)) ≤ c0⁻¹*W := by
      have hh : V^(4*n^2/(6*n-1)) ≤ W/c0 :=
        (le_div_iff₀ hc0).2 (by nlinarith only [hcurve])
      simpa only [div_eq_mul_inv,mul_comm] using hh
    exact hh.trans (hcp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW.le))
  have hsol3 := Trans.isDoubleNullSolution_of_le hsol (by norm_num : 2 ≤ 3) (by norm_num)
  have hfourth : ∀ x ∈ Icc (-U) (-W),
      |(partialV D)^[4] r (x,-V)| ≤
        C'*(sourceMonomial |x| V W (4*((2*n-1)/(2*n))+5,0,0)+
          sourceMonomial |x| V W ((2*n-1)/(2*n)+2,n-2,-1/2)+
          sourceMonomial |x| V W (0,n-3,0)) := by
    intro x hx
    have hx0 : x < 0 := hx.2.trans_lt (neg_neg_of_pos hW)
    have hxu : |x| ≤ U := by rw [abs_of_neg hx0]; linarith only [hx.1]
    have hwx : W ≤ |x| := by rw [abs_of_neg hx0]; linarith only [hx.2]
    have hh := h4R4II_domain_of_inputs hsol3 (hmap x hx) hn rfl
      (abs_pos.mpr hx0.ne) hV hW (hxu.trans hU1) hV1 hwx hK hpower
      (le_trans (by norm_num : (1:ℝ) ≤ 2) hC)
      (hrupper x hx) (hr1 x hx) (hr2 x hx) (hr3 x hx)
      (hpv x hx) (hpvv x hx) (hpvvv x hx) (hl1 x hx) (hl2 x hx) (hl3 x hx)
    exact hh.trans (mul_le_mul_of_nonneg_right hBC (by unfold sourceMonomial; positivity))
  apply hestimate U W V D Λ Ω r φ hV hV1 hcurve hWU hsol hint hr hmap hrad
  · intro x hx
    exact (hpu x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · exact hfourth
  · intro x hx
    exact (hr1 x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hr2 x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hr3 x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hru x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hruv x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hruvv x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hpv x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hpuv x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hpvv x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hpuvv x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))
  · intro x hx
    exact (hpvvv x hx).trans (mul_le_mul_of_nonneg_right hCC (by unfold sourceMonomial; positivity))

end CriticalCollapse.H4Glue
