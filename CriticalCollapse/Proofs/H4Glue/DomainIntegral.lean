module

public import CriticalCollapse.Proofs.H4Glue.DomainMajorant

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Upg277 B0.Hyp51

/-- Graph node H4-RII#exponent-bookkeeping (H4MG-CLOSE L15–21,50–69):
the commuted physical source on its actual domain satisfies the separated integral
bound from the printed B0-IN41 and H4-R4II rows. The coefficient is
chosen before the outgoing cone and the curve endpoint. No monomial
majorant, measurability or integrability hypothesis is added. -/
theorem h4Rii_exponentBookkeeping_domain_of_inputs (n c0 C : ℝ)
    (hn : 4 ≤ n) (hc0 : 0 < c0) (hC : 2 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (U W V : ℝ) (D : Set (ℝ × ℝ)) (Λ : ℝ)
      (Ω r φ : ℝ × ℝ → ℝ),
      0 < V → V ≤ 1 → c0*V^(4*n^2/(6*n-1)) ≤ W → W ≤ U →
      IsDoubleNullSolution 4 Λ D Ω r φ →
      D ⊆ closure (interior D) →
      (∀ p ∈ D, 0 < r p) →
      (∀ x ∈ Icc (-U) (-W), (x,-V) ∈ D) →
      (∀ x ∈ Icc (-U) (-W), |x|/4 ≤ r (x,-V)) →
      let c2 := (2*n-1)/(2*n)
      (∀ x ∈ Icc (-U) (-W), |(partialU D φ (x,-V))| ≤ C*(sourceMonomial |x| V W (-1,0,0)+sourceMonomial |x| V W (1-c2*(c2+1),0,0))) →
      (∀ x ∈ Icc (-U) (-W), |(((partialV D)^[4] r) (x,-V))| ≤ C*(sourceMonomial |x| V W (4*c2+5,0,0)+sourceMonomial |x| V W (c2+2,n-2,-1/2)+sourceMonomial |x| V W (0,n-3,0))) →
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
      (∫ x in (-U)..(-W), |(partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) (x,-V)|) ≤
        A*(((h4RiiMonomials n).map
          (fun m => if 0 < m.1+1 then U^(m.1+1) else 1)).sum+V^(h4RiiBeta n)) := by
  obtain ⟨A,hA,hestimate⟩ := h4Rii_physical_integral_of_monomial_majorant n c0 (1000*C^12)
    hn hc0 (by positivity)
  refine ⟨A,hA,?_⟩
  intro U W V D Λ Ω r φ hV hV1 hcurve hWU hsol hint hr hmap hrad
  dsimp only
  intro hB0IN41_pu hH4R4II hB0IN41_r1 hB0IN41_r2 hB0IN41_r3 hB0IN41_ru hB0IN41_ruv hB0IN41_ruvv hB0IN41_pv hB0IN41_puv hB0IN41_pvv hB0IN41_puvv hB0IN41_pvvv
  have hW : 0 < W := (by positivity : 0 < c0*V^(4*n^2/(6*n-1))).trans_le hcurve
  have hn0 : 0 < n := by linarith only [hn]
  have hr4 : ContDiffOn ℝ 4 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hφ4 : ContDiffOn ℝ 4 φ D := hsol.2.2.2.2.1
  have hrV : ContDiffOn ℝ 3 (partialV D r) D :=
    Calc.contDiffOn_partialV hsol.2.1 hr4
  have hφU : ContDiffOn ℝ 3 (partialU D φ) D :=
    Calc.contDiffOn_partialU hsol.2.1 hφ4
  have hsqrt : ContDiffOn ℝ 3 (fun p => Real.sqrt (r p)) D :=
    (hr4.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')
  have hsource : ContDiffOn ℝ 3 (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) D :=
    (hrV.mul hφU).div (contDiffOn_const.mul hsqrt)
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hr p hp)).ne')
  have hcont : ContinuousOn (fun x => (partialV D)^[3] (fun q => partialV D r q*partialU D φ q/(2*Real.sqrt (r q))) (x,-V)) (Icc (-U) (-W)) :=
    (Calc.contDiffOn_iterate_partialV hsol.2.1 3 0 hsource).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hmap
  apply hestimate U W V _ hV hV1 hcurve hWU hcont
  intro x hx
  have hx0 : x < 0 := hx.2.trans_lt (neg_neg_of_pos hW)
  have hh := h4Rii_sourceMajorant_domain_of_inputs hsol hint hr (hmap x hx) hn0
    (abs_pos.mpr hx0.ne) hV hW hC (hrad x hx)
  dsimp only at hh
  have hb := hh (hB0IN41_pu x hx) (hH4R4II x hx) (hB0IN41_r1 x hx) (hB0IN41_r2 x hx) (hB0IN41_r3 x hx) (hB0IN41_ru x hx) (hB0IN41_ruv x hx) (hB0IN41_ruvv x hx) (hB0IN41_pv x hx) (hB0IN41_puv x hx) (hB0IN41_pvv x hx) (hB0IN41_puvv x hx) (hB0IN41_pvvv x hx)
  have hsum : ((h4RiiMonomials n).map (sourceMonomial |x| V W)).sum =
      ((h4RiiMonomials n).map (fun m => V^m.2.1*W^m.2.2*|x|^m.1)).sum := by
    congr 1
    apply List.map_congr_left
    intro m _
    dsimp [sourceMonomial]
    ring
  rw [hsum] at hb
  exact hb

end CriticalCollapse.H4Glue
