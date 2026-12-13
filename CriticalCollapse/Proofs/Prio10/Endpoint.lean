module

public import CriticalCollapse.Proofs.BdFam.C2Regularity

@[expose] public section

namespace CriticalCollapse.Prio10

open Set Gt36 BdFam

/-- BD-DEC, endpoint passage in P65-BONDI-DIFFS L.97–102: a continuous
radial derivative inherits its positive lower bound on the closed slice. -/
theorem positive_on_closed_slice {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    {u V L : ℝ} (hV : V < 0) (hL : 0 < L)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D)
    (hDomain : ∀ x ∈ Icc V 0, (u, x) ∈ D)
    (hLower : ∀ x ∈ Ico V 0, L ≤ partialV D r (u, x)) :
    ∀ x ∈ Icc V 0, 0 < partialV D r (u, x) := by
  have hc : ContinuousOn (fun x => partialV D r (u, x)) (Icc V 0) :=
    (Calc.contDiffOn_partialV hD hr).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hDomain
  intro x hx
  apply hL.trans_le
  have hcl : closure (Ico V (0 : ℝ)) = Icc V 0 := closure_Ico hV.ne
  exact le_on_closure hLower (by rw [hcl]; exact continuousOn_const)
    (by rw [hcl]; exact hc) (by rw [hcl]; exact hx)

end CriticalCollapse.Prio10
