module

public import CriticalCollapse.Proofs.Reg41b.Context
public import CriticalCollapse.Proofs.Reg41b.AlongComm

@[expose] public section

namespace CriticalCollapse.B0

open Set

/-- Graph node B0-REG41#S2-pure-u-derivatives:
a within-domain derivative at a strict transport point gives the usual vertical slice derivative. -/
theorem reg41_slice_of_differentiableWithinAt {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {g : ℝ × ℝ → ℝ} {u V : ℝ} (hu : uIn ≤ u) (hu0 : u < 0)
    (hV : b0VC n Λ u < V) (hV0 : V < 0)
    (hg : DifferentiableWithinAt ℝ g (toUV n '' regionII n Λ uIn) (u, V)) :
    HasDerivAt (fun t => g (u, t)) (partialV (toUV n '' regionII n Λ uIn) g (u, V)) V := by
  have hl : HasDerivWithinAt (fun t : ℝ => ((u, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ))
      (Ioo (b0VC n Λ u) 0) V :=
    ((hasDerivAt_const V u).prodMk (hasDerivAt_id' V)).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ => ((u, t) : ℝ × ℝ)) (Ioo (b0VC n Λ u) 0)
      (toUV n '' regionII n Λ uIn) :=
    fun t ht => reg41_mem_R_of hn hΛ hu hu0 ht.1 ht.2
  exact (hg.hasFDerivWithinAt.comp_hasDerivWithinAt V hl hmaps).hasDerivAt (Ioo_mem_nhds hV hV0)

/-- Graph node B0-REG41#S2-pure-u-derivatives:
commute pure u derivatives through a V transport equation and integrate each one.
This is the transport argument for every Z_a, including the two required orders. -/
theorem reg41_transportAlongGood {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ)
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
  have hd := reg41_localDomain hn hΛ h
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

end CriticalCollapse.B0
