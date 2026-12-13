module

public import CriticalCollapse.Proofs.Reg41b.HigherStep

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set B0

/-- Graph node B0-REG41#S2-pure-u-derivatives: commute and integrate the transport equation on actual Region II
using its explicit local derivative geometry. No Q1-prime or Reg41Inputs
package is needed by this inductive step. -/
theorem s2_transport {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    (hd : Reg41LocalDomain (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn))
    {g H : ℝ × ℝ → ℝ} (hgs : Reg41LocalSmooth (toUV n '' regionII n Λ uIn)
      (reg41Above n Λ uIn) g)
    (heq : EqOn (partialV (toUV n '' regionII n Λ uIn) g) H (reg41Above n Λ uIn))
    (m : ℕ) (hH : Reg41AlongGood (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) true m H) :
    Reg41AlongGood (toUV n '' regionII n Λ uIn) (reg41Above n Λ uIn)
      (reg41Strip n Λ uIn) true m g := by
  let R := toUV n '' regionII n Λ uIn
  let A := reg41Above n Λ uIn
  let S := reg41Strip n Λ uIn
  intro j hj
  obtain ⟨F, hFc, hFe⟩ := hH j hj
  have hgjs := reg41LocalSmooth_along hd true j hgs
  have hgjc : ContinuousOn (reg41Along R true j g) A :=
    fun p hp => ((hgjs 0 p hp).continuousWithinAt).mono hd.subset
  have heqj : EqOn (partialV R (reg41Along R true j g)) (reg41Along R true j H) A := by
    have h1 := (reg41Local_along_partial_comm hd true false j hgs).symm
    simp only [reg41Partial_false] at h1
    exact h1.trans (reg41Along_congr hd true j heq)
  obtain ⟨G, hGc, hGe⟩ := reg41_extend_above_of_slice hn hΛ hgjc (H := F) (fun u hu hu0 V hV hV0 => by
    have hp : ((u, V) : ℝ × ℝ) ∈ A := ⟨hu, hu0, hV, hV0⟩
    apply (reg41_slice_of_differentiableWithinAt hn hΛ hu hu0 hV hV0
      (reg41LocalSmooth_diff hgjs hp)).congr_deriv
    exact (heqj hp).trans (hFe hp).symm) hFc
  exact ⟨G, by simpa only [reg41_above_union_cone hΛ] using hGc, hGe⟩

end CriticalCollapse.B0ChainA
