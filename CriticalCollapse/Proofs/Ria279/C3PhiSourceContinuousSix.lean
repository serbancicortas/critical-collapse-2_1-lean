module

public import CriticalCollapse.Proofs.Ria279.OpenRestrictionSix
public import CriticalCollapse.Proofs.Ria279.C3PhiWaveRegularSix

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Rij276

/-- Graph node RIB-C3PHI, bulk regularity (RI-GAPS-B L306–321):
the actual twice differentiated weighted wave source is continuous off
Gamma within the original D, under only source regularity. -/
theorem ribC3phi_waveSecond_continuous_off6 {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hpos : ∀ q ∈ D, q.1 < q.2 → 0 < r q) :
    ContinuousOn (partialV D (partialV D (partialU D (partialV D
      (fun q => Real.sqrt (r q)*(φ q-phi c q)))))) (D ∩ {q : ℝ × ℝ | q.1 < q.2}) := by
  let w := fun q => Real.sqrt (r q)*(φ q-phi c q)
  let O := {q : ℝ × ℝ | q.1 < q.2}
  let E := D ∩ O
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hED : E ⊆ D := inter_subset_left
  have hE : UniqueDiffOn ℝ E := hs.2.1.inter hO
  have hse := Model2.isDoubleNullSolution_mono hs hED hE
  have hE0 := hED.trans hD0
  have hRE : ∀ q ∈ E, 0 < r q := fun q hq => hpos q hq.1 hq.2
  have he : EqOn (partialU E (partialV E w)) (partialU D (partialV D w)) E := by
    intro q hq
    have heV : EqOn (partialV E w) (partialV D w) E :=
      fun z hz => (partials_inter_open6 hO hz.2 w).2
    rw [partialU_congr heV hq,(partials_inter_open6 hO hq.2 (partialV D w)).1]
  have heV : EqOn (partialV E (partialU E (partialV E w)))
      (partialV D (partialU D (partialV D w))) E := by
    intro q hq
    rw [partialV_congr he hq,(partials_inter_open6 hO hq.2 _).2]
  have heVV : EqOn (partialV E (partialV E (partialU E (partialV E w))))
      (partialV D (partialV D (partialU D (partialV D w)))) E := by
    intro q hq
    rw [partialV_congr heV hq,(partials_inter_open6 hO hq.2 _).2]
  have hG2 := ribC3phi_waveRegular6 (c := c) hse hE0 (fun _ hq => hq.2) hRE
  have hc := (contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1) hG2 hE) hE).continuousOn
  exact hc.congr (fun q hq => (heVV hq).symm)

end CriticalCollapse.Ria279
