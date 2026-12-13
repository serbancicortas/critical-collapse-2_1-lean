module

public import CriticalCollapse.Proofs.Prio7.RegionIPositivity
public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section
namespace CriticalCollapse.Prio7
open Set B0

/-- Graph node RR-63-B(iv) (BRANCH-NEGATIVE, BN-05(c),(f)):
on a negative outgoing slice of Region I, the original v chart and
the paper's V chart both give a positive outgoing radius derivative.
The V calculation uses the actual inverse power map on its preimage
slice, so it also applies to one-sided derivatives at the boundaries. -/
theorem rr63B_outgoingPaperChart {n : ℕ} (hn : 4 ≤ n)
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {u v : ℝ}
    (hv : v < 0) (hr : DifferentiableWithinAt ℝ r D (u,v))
    (hout : 0 < partialV D r (u,v)) :
    HasDerivWithinAt (fun t => r (u,t)) (partialV D r (u,v))
        {t | (u,t) ∈ D} v ∧
    let w := b0Vchart n v
    let J := 2*(n : ℝ)*|w|^(2*(n : ℝ)-1)
    0 < partialV D r (u,v)*J ∧
      HasDerivWithinAt (fun t => r (u,b0vOfV n t))
        (partialV D r (u,v)*J) {t | (u,b0vOfV n t) ∈ D} w := by
  let I := {t | (u,t) ∈ D}
  have hs : HasDerivWithinAt (fun t => r (u,t)) (partialV D r (u,v)) I v :=
    LocPos.hasDerivWithinAt_sliceV hr (fun _ ht => ht)
  refine ⟨hs,?_⟩
  intro w J
  have hw : w < 0 := b0Vchart_neg hv
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn0 : (2 * (n : ℝ)) ≠ 0 := by positivity
  have hleft : b0vOfV n w = v := by
    dsimp only [w,b0vOfV,b0Vchart]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _),
      ← Real.rpow_mul (abs_nonneg v),one_div,inv_mul_cancel₀ hn0,Real.rpow_one,
      abs_of_neg hv,neg_neg]
  have hJ : 0 < J :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hw.ne) _)
  have hd : HasDerivAt (b0vOfV n) J w := by
    change HasDerivAt (fun t : ℝ => -(|t|^(2*(n : ℝ)))) J w
    convert ((hasDerivAt_abs_neg hw).rpow_const
      (p := 2*(n : ℝ)) (Or.inl (abs_pos.mpr hw.ne).ne')).neg using 1 <;>
      (try dsimp only [J]) <;> ring
  have hm : MapsTo (b0vOfV n) {t | (u,b0vOfV n t) ∈ D} I := fun _ ht => ht
  rw [← hleft] at hs
  have hcomp := hs.comp w hd.hasDerivWithinAt hm
  rw [hleft] at hcomp
  exact ⟨mul_pos hout hJ,hcomp⟩

end CriticalCollapse.Prio7
