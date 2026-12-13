module

public import CriticalCollapse.Proofs.RiiEps.SourceJacobian
public import CriticalCollapse.Proofs.RrChainA.SourceOutgoingWeights
public import CriticalCollapse.Proofs.RrChainC.Coordinate
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set GammaCe Elem Rrx294

/-- Graph node RIIE2-CIN (source L.2686--2689; review C5), actual-data
width step. The landed RR-65-1 whole-cone proof supplies both background
trace comparisons, including its Region I part and the V=0 endpoint.
Continuity follows from the actual solution. No quantitative background
trace or Jacobian estimate is assumed. The coefficient and initial cone
threshold precede the cone, epsilon and characteristic data; the displayed
finite epsilon minimum gives the actual integral's quadratic and square-root
width bounds. The two undifferentiated trace matches are source chart data. -/
theorem source_width_from_characteristic_data (n : ℕ) (hn : 4 ≤ n)
    (L : ℝ) (hL : L < 0) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ C ≥ (1 : ℝ),
    let k := Real.log 2/(n : ℝ)
    let M := max 1 (|L|^2)
    let eps0 := min (min (1/16 : ℝ) (k^3/(27*(4*C*M+1)))) (k^3/(27*(M+1)))
    0 < eps0 ∧ eps0 ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U0) 0, ∀ eps : ℝ, 0 < eps → eps ≤ eps0 →
    uIn ≤ sourceConeCutoff eps → ∀ V0 : ℝ, 0 ≤ V0 →
    ∀ (D : NonCollapsingInteriorData (sourceConeCutoff eps) eps L)
      (E : NonCollapsingExteriorData D (epsilonSeam (b0c n) L eps)
        (epsilonVSeam n (b0c n) L eps) V0),
    let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 L S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog (b0c n)) D.OmegaSq D.radius D.phi →
    (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
      E.radius (sourceConeCutoff eps,V) = D.radius (Eiib299.chartW n (sourceConeCutoff eps,V))) →
    (∀ V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0, V < 0 →
      E.OmegaSq (sourceConeCutoff eps,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (sourceConeCutoff eps,V))) →
    let gamma := fun V => E.OmegaSq (sourceConeCutoff eps,V)/
      partialV E.domain E.radius (sourceConeCutoff eps,V)
    ContinuousOn gamma (Icc (sourceStripEndpoint n L eps) 0) ∧
    (∀ V ∈ Icc (sourceStripEndpoint n L eps) 0,
      |sourceConeCutoff eps|^((b0c n)^2) /
        (C*(|sourceConeCutoff eps|^((b0c n)^2+2)+|V|^(2*(n : ℝ)-1))) ≤ gamma V ∧
      gamma V ≤ C*|sourceConeCutoff eps|^((b0c n)^2) /
        (|sourceConeCutoff eps|^((b0c n)^2+2)+|V|^(2*(n : ℝ)-1))) ∧
    sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps) < 0 ∧
    |sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps)| ≤ eps^2 ∧
    |sourceRenormalizedCoordinate n eps gamma (sourceStripEndpoint n L eps)|^((1 : ℝ)/2) ≤ eps := by
  obtain ⟨U0,hU0,hU01,A,hA,hweights⟩ := RrChainA.rr651_sourceOutgoingWeights n hn L hL
  let C := 2*A
  have hC : 1 ≤ C := by dsimp [C]; linarith
  obtain ⟨heps0,heps016,hwidth⟩ := source_width_of_gamma n hn hL hC
  refine ⟨U0,hU0,hU01,C,hC,heps0,heps016,?_⟩
  intro uIn huIn eps heps heps0' huEnd V0 hV0 D E S hsol hcenter hradius hlapse
  have hc : (b0c n)^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := by
    rw [b0Par_c_sq n hn]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hEnd : epsilonVSeam n (b0c n) L eps = sourceStripEndpoint n L eps := by
    simp only [epsilonVSeam,epsilonSeam,Eps290.vCurveEps_eq_vCurve,
      NCData.cEps,sourceStripEndpoint,sourceConeCutoff,uEps]
  have hw := hweights (b0c n) hc uIn huIn eps heps huEnd V0 hV0 D E hsol hcenter hradius hlapse
  let gamma := fun V => E.OmegaSq (sourceConeCutoff eps,V)/
    partialV E.domain E.radius (sourceConeCutoff eps,V)
  have hgpos (V : ℝ) (hV : V ∈ Icc (sourceStripEndpoint n L eps) 0) : 0 < gamma V := by
    have hx : V ∈ Icc (epsilonVSeam n (b0c n) L eps) V0 := by
      rw [hEnd]
      exact ⟨hV.1,hV.2.trans hV0⟩
    exact div_pos (E.solution.2.2.2.2.2.1 _ (E.cone V hx)) (E.dRadius_pos V hx)
  have hgc : ContinuousOn gamma (Icc (sourceStripEndpoint n L eps) 0) := by
    have hlog : ContinuousOn (fun V => Real.log (gamma V)) (Icc (sourceStripEndpoint n L eps) 0) := by
      intro V hV
      have hx : V ∈ Icc (epsilonVSeam n (b0c n) L eps) V0 := by
        rw [hEnd]
        exact ⟨hV.1,hV.2.trans hV0⟩
      exact ((solution_logGamma_derivative E.solution E.cone E.dRadius_pos hx).continuousWithinAt).mono
        (fun _ ht => ⟨by simpa only [hEnd] using ht.1,ht.2.trans hV0⟩)
    apply (Real.continuous_exp.comp_continuousOn hlog).congr
    intro V hV
    exact (Real.exp_log (hgpos V hV)).symm
  have hgamma : ∀ V ∈ Icc (sourceStripEndpoint n L eps) 0,
      |sourceConeCutoff eps|^((b0c n)^2) /
        (C*(|sourceConeCutoff eps|^((b0c n)^2+2)+|V|^(2*(n : ℝ)-1))) ≤ gamma V ∧
      gamma V ≤ C*|sourceConeCutoff eps|^((b0c n)^2) /
        (|sourceConeCutoff eps|^((b0c n)^2+2)+|V|^(2*(n : ℝ)-1)) := by
    intro V hV
    have hVI : V ∈ Icc (epsilonVSeam n (b0c n) L eps) 0 := by rwa [hEnd]
    have hh := (hw V hVI).1
    let T := |sourceConeCutoff eps|^((b0c n)^2)
    let W := |sourceConeCutoff eps|^((b0c n)^2+2)+|V|^(2*(n : ℝ)-1)
    have hT : 0 < T := by
      dsimp [T,sourceConeCutoff]
      rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      positivity
    have hU : 0 < |sourceConeCutoff eps| := by
      dsimp [sourceConeCutoff]
      rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      positivity
    have hW : 0 < W := by dsimp [W]; positivity
    have hA0 : 0 < A := by linarith
    have hg : 0 < gamma V := hgpos V hV
    change A⁻¹*W ≤ 2*T/gamma V ∧ 2*T/gamma V ≤ 2*A*W at hh
    change T/(C*W) ≤ gamma V ∧ gamma V ≤ C*T/W
    constructor
    · apply (div_le_iff₀ (mul_pos (by dsimp [C]; positivity) hW)).mpr
      have hupper := (div_le_iff₀ hg).mp hh.2
      dsimp [C]
      nlinarith
    · apply (le_div_iff₀ hW).mpr
      have hlower := (le_div_iff₀ hg).mp hh.1
      have hmul := mul_le_mul_of_nonneg_left hlower hA0.le
      have hid : A*(A⁻¹*W*gamma V) = W*gamma V := by
        field_simp
      rw [hid] at hmul
      dsimp [C]
      nlinarith
  exact ⟨hgc,hgamma,hwidth eps gamma heps heps0' hgc hgamma⟩

end CriticalCollapse.RiiEps
