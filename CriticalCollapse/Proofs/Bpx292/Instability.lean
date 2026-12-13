module

public import CriticalCollapse.Proofs.Bpx292.Gauge

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- BP-INST, last assembly step: the
trapped-strip conclusion of BP-INST#apply-TSC and the curve limit imply
trapped points in the source gauge rectangles and accumulation at `b_Γ`.
The gauge and its inverse are the actual source functions, not extra premises. -/
theorem bpInst_from_applyTSC {Λ R vStar uDprime : ℝ} (hΛ : Λ < 0)
    (hv : 0 < vStar) (hvr : vStar < 2 * R) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (huD : uDprime ∈ Ioo (-vStar) 0) (vSharp : ℝ → ℝ)
    (hcurve : Tendsto vSharp (𝓝[<] 0) (𝓝 0))
    (BP_INST_apply_TSC : ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, incomingInverse r0 vStar uBar ≤ q.1 ∧ q.1 < vStar ∧
        vStar ≤ q.2 ∧ q.2 ≤ vStar + vSharp uBar ∧ partialV D r q < 0) :
    (∃ uDprime ∈ Ioo (-vStar) 0, ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, uBar ≤ incomingGauge r0 vStar q.1 ∧ incomingGauge r0 vStar q.1 < 0 ∧
        0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp uBar ∧ partialV D r q < 0) ∧
    (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} := by
  obtain ⟨hmono, hinv, hlim⟩ := bpGauge_inverse_limit hΛ hv hvr hd0 hD₀Dom
  have hstrip : ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, uBar ≤ incomingGauge r0 vStar q.1 ∧ incomingGauge r0 vStar q.1 < 0 ∧
        0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp uBar ∧ partialV D r q < 0 := by
    intro uBar huBar
    obtain ⟨q, hq, hqu, hqv, hq2, hq2', htrap⟩ := BP_INST_apply_TSC uBar huBar
    have hi := hinv uBar ⟨huD.1.le.trans huBar.1, huBar.2⟩
    have hqI : q.1 ∈ Ico 0 vStar := ⟨hi.1.1.trans hqu, hqv⟩
    have hineq := hmono.monotoneOn hi.1 hqI hqu
    rw [hi.2] at hineq
    have hnegative : incomingGauge r0 vStar q.1 < 0 := by
      have hpD : (q.1, vStar) ∈ D₀ := by
        rw [hD₀Dom]
        exact ⟨⟨hqI.1, hqI.2.le, hvr.le⟩, hqI.2⟩
      have hh := hd0.2.2.2.2.2.2.1 _ hpD
      have hrpos : 0 < r0 (q.1, vStar) := by
        apply lt_of_le_of_ne hh.1
        intro he
        have hc : q.1 = vStar := hh.2.mp he.symm
        exact hqI.2.ne hc
      dsimp only [incomingGauge]
      linarith
    exact ⟨q, hq, hineq, hnegative, by linarith, by linarith, htrap⟩
  refine ⟨⟨uDprime, huD, hstrip⟩, ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hεu := hlim.eventually (Ioi_mem_nhds (show vStar - ε < vStar by linarith))
  have hεv := hcurve.eventually (Iio_mem_nhds hε)
  obtain ⟨uBar, huBar, hεu', hεv'⟩ :=
    (eventually_and.mpr ⟨Ioo_mem_nhdsLT huD.2, eventually_and.mpr ⟨hεu, hεv⟩⟩).exists
  obtain ⟨q, hq, hqu, hqv, hq2, hq2', htrap⟩ := BP_INST_apply_TSC uBar ⟨huBar.1.le, huBar.2⟩
  refine ⟨q, ⟨hq, htrap⟩, ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  apply max_lt
  · rw [abs_lt]
    constructor <;> linarith
  · rw [abs_lt]
    constructor <;> linarith

end CriticalCollapse.Bpx292
