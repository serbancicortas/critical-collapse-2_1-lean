module

public import CriticalCollapse.Proofs.Rii283.BulkSourceGeometry
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull Riixi300

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy: the inverse source chart preserves unique derivatives
on every nondegenerate integration rectangle. -/
lemma chart_image_uniqueDiff {n : ℕ} (hn : 1 ≤ n) {P : Set (ℝ × ℝ)}
    (hP : UniqueDiffOn ℝ P) (hneg : ∀ q ∈ P, q.2 < 0) :
    UniqueDiffOn ℝ (Eiib299.chartW n '' P) := by
  apply hP.image (fun q hq => (Eiib299.chartW_hasFDerivAt (hneg q hq)).hasFDerivWithinAt)
  intro q hq
  apply Function.Surjective.denseRange
  intro z
  let k : ℝ := 2 * (n : ℝ) * |q.2| ^ (2 * n - 1)
  have hk : k ≠ 0 := by
    dsimp [k]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega)))
      (pow_ne_zero _ (abs_ne_zero.mpr (hneg q hq).ne))
  refine ⟨(z.1, z.2 / k), ?_⟩
  ext
  · rfl
  · change k * (z.2 / k) = z.2
    exact mul_div_cancel₀ _ hk

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy: restriction to RI and the actual chart image preserves
the frozen source solution, so landed boundary estimates apply there. -/
theorem solution_on_chart_union {n : ℕ} (hn : 4 ≤ n) {c Λ uIn uTilde vTilde : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ
      (regionI c Λ uIn ∪ regionIIBootXi c Λ uIn uTilde vTilde) Ω2 r φ)
    (hRI : UniqueDiffOn ℝ (regionI c Λ uIn))
    {p : ℝ × ℝ} (hp : p ∈ regionIIBootXi c Λ uIn uTilde vTilde)
    (hnd : coordV n (vCurve c Λ p.1) < coordV n p.2) :
    IsDoubleNullSolution 2 Λ
      (regionI c Λ uIn ∪ Eiib299.chartW n ''
        regionIIRect n c Λ uIn p.1 (coordV n p.2)) Ω2 r φ := by
  have hpP : (p.1, coordV n p.2) ∈ regionIIV n c Λ uIn := ⟨p, hp.1, rfl⟩
  have hP := (SmallB151.regionIIRect_geometry hn hc hΛ hpP hnd).1
  have hneg (q : ℝ × ℝ) (hq : q ∈ regionIIRect n c Λ uIn p.1 (coordV n p.2)) : q.2 < 0 :=
    ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn q).1 hq.1).2.2.2
  have hI := chart_image_uniqueDiff (by omega : 1 ≤ n) hP hneg
  apply Model2.isDoubleNullSolution_mono hSol
  · intro q hq
    rcases hq with hq | ⟨x, hx, rfl⟩
    · exact Or.inl hq
    · exact Or.inr (Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hTilde hp hx)
  · intro q hq
    rcases hq with hq | hq
    · exact (hRI q hq).mono subset_union_left
    · exact (hI q hq).mono subset_union_right

end CriticalCollapse.RiiOwnerA
