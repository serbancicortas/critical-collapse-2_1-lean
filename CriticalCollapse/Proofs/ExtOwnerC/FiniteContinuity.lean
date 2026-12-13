module

public import CriticalCollapse.Proofs.ExtOwnerC.RectangleContinuity
public import Mathlib.Topology.Order.Lattice

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P5IMP-DCONT, finite maximum assembly
: the simultaneous compact-rectangle
continuity argument for any finite nonempty family. The maximum and its
continuity are constructed internally, including the degenerate corner. -/
theorem p5impDcont_finite_rectangles {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b T : ℝ} (hab : a < b) (hT : 0 < T) (q : ι → ℝ × ℝ → ℝ)
    (hq : ∀ i, ContinuousOn (q i) (Icc a b ×ˢ Icc 0 T))
    (hzero : ∀ i, q i (b,0) = 0)
    (himprove : ∀ c ∈ Icc a b, ∀ t ∈ Icc 0 T,
      (∀ p ∈ Icc c b ×ˢ Icc 0 t, ∀ i, q i p ≤ 1) →
      ∀ p ∈ Icc c b ×ˢ Icc 0 t, ∀ i, q i p ≤ 1/2) :
    ∀ p ∈ Icc a b ×ˢ Icc 0 T, ∀ i, q i p ≤ 1/2 := by
  classical
  let Q := fun p => Finset.univ.sup' Finset.univ_nonempty (fun i => q i p)
  have hQ : ContinuousOn Q (Icc a b ×ˢ Icc 0 T) :=
    ContinuousOn.finset_sup'_apply Finset.univ_nonempty (fun i hi => hq i)
  have hQ0 : Q (b,0) = 0 := by
    dsimp [Q]
    simp_rw [hzero]
    simp
  have hge (i : ι) (p : ℝ × ℝ) : q i p ≤ Q p :=
    Finset.le_sup' (f := fun i => q i p) (Finset.mem_univ i)
  have hbnd := p5impDcont_rectangles hab hT hQ hQ0 (by
    intro t ht hunit
    have hc : b+t*(a-b) ∈ Icc a b := by constructor <;> nlinarith [ht.1,ht.2]
    have htv : t*T ∈ Icc 0 T := ⟨mul_nonneg ht.1 hT.le,(mul_le_mul_of_nonneg_right ht.2 hT.le).trans_eq (one_mul T)⟩
    have hhalf := himprove _ hc _ htv (fun p hp i => (hge i p).trans (hunit p hp))
    intro p hp
    exact (Finset.sup'_le_iff Finset.univ_nonempty (fun i => q i p)).mpr (fun i hi => hhalf p hp i))
  exact fun p hp i => (hge i p).trans (hbnd p hp)

end CriticalCollapse.ExtOwnerC
