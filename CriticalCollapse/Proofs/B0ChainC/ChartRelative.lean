module

public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds
public import CriticalCollapse.Proofs.B0ChainA.In41Smooth

@[expose] public section
namespace CriticalCollapse.B0ChainC
open Set B0 B0x287 Elem DoubleNull

/-- Graph node B0-BG, interior A4 import (BRANCH-ZERO L.114-144):
the approximate radius derivative has the exact null-chart Jacobian. -/
theorem b0_dVa_chart (n : ℕ) (Λ : ℝ) (p : ℝ × ℝ) (hV : p.2 < 0) :
    (2*(n : ℝ)*|p.2|^(2*(n : ℝ)-1)) * dvRA (b0c n) Λ (Eiib299.chartW n p) =
      (n : ℝ)*|p.2|^(2*(n : ℝ)-1) +
      (n : ℝ)*(4 : ℝ)^(-2*b0c n^2-1/2)*(|Λ|/(b0c n^2+2)) *
        |p.2|^(2*(n : ℝ)-1-2*(n : ℝ)*b0c n^2)*|p.1|^(b0c n^2+2) := by
  have hpos : 0 < |p.2| := abs_pos.mpr hV.ne
  have he : |- |p.2|^(2*n)|^(-(b0c n)^2) =
      |p.2|^(-2*(n : ℝ)*b0c n^2) := by
    rw [abs_neg,abs_of_nonneg (pow_nonneg (abs_nonneg _) _),
      ← Real.rpow_natCast,← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    ring
  have hm : |p.2|^(2*(n : ℝ)-1-2*(n : ℝ)*b0c n^2) =
      |p.2|^(2*(n : ℝ)-1)*|p.2|^(-2*(n : ℝ)*b0c n^2) := by
    rw [show 2*(n : ℝ)-1-2*(n : ℝ)*b0c n^2 =
      (2*(n : ℝ)-1)+(-2*(n : ℝ)*b0c n^2) by ring,Real.rpow_add hpos]
  simp only [dvRA,Eiib299.chartW,he,hm]
  ring


/-- Graph node B0-BG, interior A4 import: transport the relative radius
error with its exact coefficient through the source null chart. -/
theorem b0_relative_chart {n : ℕ} {Λ C : ℝ} {R P : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ} (hP : UniqueDiffOn ℝ P)
    (hneg : ∀ p ∈ P, p.2 < 0) (hmap : MapsTo (Eiib299.chartW n) P R)
    (hr : DifferentiableOn ℝ r R) (hn : 1 ≤ n)
    (hRel : ∀ q ∈ R, |partialV R r q-dvRA (b0c n) Λ q| ≤
      C*|dvRA (b0c n) Λ q| *|q.1|^(2-b0alpha n)) :
    ∀ p ∈ P,
      let dVa := (n : ℝ)*|p.2|^(2*(n : ℝ)-1) +
        (n : ℝ)*(4 : ℝ)^(-2*b0c n^2-1/2)*(|Λ|/(b0c n^2+2)) *
          |p.2|^(2*(n : ℝ)-1-2*(n : ℝ)*b0c n^2)*|p.1|^(b0c n^2+2)
      |partialV P (fun q => r (Eiib299.chartW n q)) p-dVa| ≤
        C*|dVa| *|p.1|^(2-b0alpha n) := by
  intro p hp dVa
  have hd := (RiiOwnerB.chart_partials hP hneg hmap hr hp).2
  have hc := b0_dVa_chart n Λ p (hneg p hp)
  let J := 2*(n : ℝ)*|p.2|^(2*(n : ℝ)-1)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  change J*dvRA (b0c n) Λ (Eiib299.chartW n p) = dVa at hc
  have hexp : ((2*n-1 : ℕ) : ℝ) = 2*(n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    rfl
  simp only [← Real.rpow_natCast,hexp] at hd
  change partialV P (fun q => r (Eiib299.chartW n q)) p = J * _ at hd
  rw [hd,← hc,← mul_sub,abs_mul,abs_of_nonneg hJ]
  have h := mul_le_mul_of_nonneg_left (hRel _ (hmap hp)) hJ
  simpa only [Eiib299.chartW] using h.trans_eq (by
    rw [abs_mul,abs_of_nonneg hJ]
    simp only [Eiib299.chartW]
    ring)

end CriticalCollapse.B0ChainC
