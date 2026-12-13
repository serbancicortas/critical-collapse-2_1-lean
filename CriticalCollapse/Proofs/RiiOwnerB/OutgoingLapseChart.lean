module

public import CriticalCollapse.Proofs.RiiOwnerB.LapseChart
public import CriticalCollapse.Proofs.RiiOwnerB.OutgoingLapseTrace

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1774–1779): the normalized physical lapse is differentiable within
its actual source carrier; its negative-coordinate logarithm is legitimate. -/
theorem renormalized_lapse_differentiable {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hneg : ∀ p ∈ D, p.2 < 0) (hΩ : DifferentiableOn ℝ Ω D)
    (hpos : ∀ p ∈ D, 0 < Ω p) (c N : ℝ) (hN : 0 < N) :
    DifferentiableOn ℝ (fun p => Real.log (2*N*|p.2|^(c^2)*Ω p)) D := by
  have ho := hΩ.log (fun p hp => (hpos p hp).ne')
  have hv : DifferentiableOn ℝ (fun p : ℝ × ℝ => Real.log (-p.2)) D :=
    differentiableOn_snd.neg.log (fun p hp => neg_ne_zero.mpr (hneg p hp).ne)
  apply ((ho.add (hv.const_mul (c^2))).add (differentiableOn_const (Real.log (2*N)))).congr
  intro p hp
  have hy : 0 < |p.2| := abs_pos.mpr (hneg p hp).ne
  rw [Real.log_mul (mul_ne_zero (by positivity : 2*N ≠ 0) (Real.rpow_pos_of_pos hy _).ne') (hpos p hp).ne',
    Real.log_mul (by positivity : 2*N ≠ 0) (Real.rpow_pos_of_pos hy _).ne',Real.log_rpow hy,
    abs_of_neg (hneg p hp)]
  simp only [Pi.add_apply]
  ring

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V
(arXiv v1 L.1774–1779): exact outgoing chart conversion for the renormalized
logarithmic lapse, with canonical-weight cancellation and within-domain
partial derivatives on both carriers. -/
theorem chart_log_lapse_partialV {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) {D P : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hP : UniqueDiffOn ℝ P) (hneg : ∀ p ∈ P, p.2 < 0)
    (hmap : MapsTo (Eiib299.chartW n) P D) (hnegD : ∀ p ∈ D, p.2 < 0)
    (hΩ : DifferentiableOn ℝ Ω D) (hpos : ∀ p ∈ D, 0 < Ω p)
    {p : ℝ × ℝ} (hp : p ∈ P) :
    partialV P (fun q => Real.log ((2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n q))) p =
      (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*
        partialV D (fun q => Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω q)) (Eiib299.chartW n p) := by
  have hf := renormalized_lapse_differentiable hnegD hΩ hpos c (n:ℝ)
    (by exact_mod_cast (by omega : 0 < n))
  have heq : EqOn (fun q => Real.log ((2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n q)))
      (fun q => Real.log (2*(n:ℝ)*|(Eiib299.chartW n q).2|^(c^2)*Ω (Eiib299.chartW n q))) P := by
    intro q hq
    dsimp only [Eiib299.chartW]
    rw [(canonical_chart_weight hn hc (hneg q hq)).1]
  rw [partialV_congr heq hp,(chart_partials hP hneg hmap hf hp).2]
  have hncast : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]; push_cast; rfl
  rw [← hncast,Real.rpow_natCast]

end CriticalCollapse.RiiOwnerB
