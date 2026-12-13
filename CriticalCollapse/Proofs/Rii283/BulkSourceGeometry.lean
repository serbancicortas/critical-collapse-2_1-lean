module

public import CriticalCollapse.Proofs.Rii283.BulkTransport

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1553, L.1598–1604):
a point's source integration region is contained in the containing bootstrap region. -/
lemma sourceBoot_subset {c Λ uIn uTilde vTilde : ℝ} (hc : c ≠ 0) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn) {p : ℝ × ℝ}
    (hp : p ∈ Riixi300.regionIIBoot c Λ uIn uTilde vTilde) :
    Riixi300.regionIIBoot c Λ uIn p.1 p.2 ⊆ Riixi300.regionIIBoot c Λ uIn uTilde vTilde := by
  intro q hq
  exact Riixi300.mem_regionIIBoot_of_segment hc hΛ hTilde.2.2.2 hp
    ⟨hq.2.1, hq.2.2.1⟩ ⟨hq.1.2.2.1, hq.2.2.2⟩

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1477, L.1494):
the inverse coordinate chart sends every weak source integration rectangle
into its literal (u,v) bootstrap carrier. -/
lemma chart_rect_mapsTo_boot {n : ℕ} (hn : 4 ≤ n) {c Λ uIn uTilde vTilde : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn) {p : ℝ × ℝ}
    (hp : p ∈ Riixi300.regionIIBoot c Λ uIn uTilde vTilde) :
    MapsTo (Eiib299.chartW n) (regionIIRect n c Λ uIn p.1 (coordV n p.2))
      (Riixi300.regionIIBoot c Λ uIn uTilde vTilde) := by
  have hn1 : 1 ≤ n := by omega
  have hq0 := (Eiib299.csq_bounds_of_eq hn hc).2.2.1
  have hcn : c ≠ 0 := by intro hz; simp [hz] at hq0
  have hV0 : coordV n p.2 < 0 := SmallB151.coordV_neg hp.1.2.2.2
  intro q hq
  have hqp := (SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq.1
  have hmapR : Eiib299.chartW n q ∈ regionII c Λ uIn := by
    rcases hq.1 with ⟨z, hz, hze⟩
    have hqz : q = (z.1, coordV n z.2) := hze.symm
    rw [hqz]
    simpa only [Eiib299.chartW, SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hqv : (Eiib299.chartW n q).2 ≤ p.2 := by
    change -|q.2| ^ (2 * n) ≤ p.2
    have habs : |coordV n p.2| ≤ |q.2| := by
      rw [abs_of_neg hV0, abs_of_neg hqp.2.2.2]
      linarith only [hq.2.2.2.2]
    have hpow := pow_le_pow_left₀ (abs_nonneg (coordV n p.2)) habs (2 * n)
    have hback := SmallB151.negPow_coordV hn1 hp.1.2.2.2.le
    linarith only [hpow, hback]
  have hqu : q.1 ∈ Icc p.1 (uCurve c Λ p.2) := by
    refine ⟨hq.2.1, ?_⟩
    simpa only [SmallB151.negPow_coordV hn1 hp.1.2.2.2.le] using hq.2.2.1
  exact Riixi300.mem_regionIIBoot_of_segment hcn hΛ hTilde.2.2.2 hp hqu ⟨hmapR.2.2.1, hqv⟩

end CriticalCollapse.Rii283.Bulk
